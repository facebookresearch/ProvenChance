#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Shared, dependency-free verification utilities. No network or shell commands."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ENV = dict(os.environ, LEAN_NUM_THREADS=os.environ.get(
    "LEAN_NUM_THREADS", str(min(4, os.cpu_count() or 1))))
EXCLUDED_TOP_LEVEL = {".lake", ".git", ".scratch", "dist", "lake-packages"}
CHAR_LITERAL = re.compile(r"'(?:[^'\\\r\n]|\\(?:u\{[0-9A-Fa-f]+\}|u[0-9A-Fa-f]{4}|x[0-9A-Fa-f]{2}|[^\r\n]))'")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def project_sources() -> list[Path]:
    sources: list[Path] = []
    for directory, children, files in os.walk(ROOT, followlinks=False):
        at_root = Path(directory) == ROOT
        children[:] = sorted(name for name in children
                             if name != "__pycache__" and
                             not (at_root and name in EXCLUDED_TOP_LEVEL))
        for name in children:
            require(not (Path(directory) / name).is_symlink(),
                    f"project source directory must not be a symlink: {Path(directory) / name}")
        for name in sorted(files):
            if name.endswith(".lean"):
                path = Path(directory) / name
                require(not path.is_symlink(), f"Lean source must not be a symlink: {path}")
                sources.append(path)
    return sorted(sources)


def module_name(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def package_version() -> str:
    match = re.search(r'^version = "([0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z]+(?:[.-][0-9A-Za-z]+)*)?)"$',
                      (ROOT / "lakefile.toml").read_text(), re.MULTILINE)
    require(match is not None, "missing package version")
    return match.group(1)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def compiled_module_fingerprint(modules: list[str]) -> dict:
    result = {}
    for module in modules:
        base = ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
        parts = {"public": base, "server": Path(str(base) + ".server"),
                 "private": Path(str(base) + ".private")}
        require(all(path.is_file() for path in parts.values()), f"incomplete module data for {module}")
        result[module] = {part: sha256(path) for part, path in parts.items()}
    return result


def native_executable_fingerprint() -> dict:
    return {name: sha256(ROOT / ".lake/build/bin" / name)
            for name in ("provenchance", "stochastic_tests", "stochastic_export")}


def source_fingerprint() -> dict[str, object]:
    """Bind checks to every Lean source, harness, dependency pin, and test fixture."""
    paths = set(project_sources())
    paths.update((ROOT / "scripts").glob("*.py"))
    paths.update((ROOT / "scripts").glob("*.json"))
    paths.update((ROOT / "scripts").glob("*.txt"))
    paths.update((ROOT / "scripts/native_reference_templates").glob("*.lean.in"))
    paths.update((ROOT / "containers").glob("*.py"))
    paths.update((ROOT / "containers").glob("*.json"))
    paths.update(path for path in (ROOT / "tools/nanoda").rglob("*") if path.is_file())
    paths.update((ROOT / "docs").glob("*.schema.json"))
    paths.update((ROOT / ".github" / "workflows").glob("*.yml"))
    paths.update((ROOT / "examples").glob("*"))
    paths.update(ROOT / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                                         ".dockerignore", "Dockerfile", "Dockerfile.checker"))
    files = {path.relative_to(ROOT).as_posix(): sha256(path)
             for path in sorted(paths) if path.is_file()}
    encoded = json.dumps(files, sort_keys=True, separators=(",", ":")).encode()
    return {"sha256": hashlib.sha256(encoded).hexdigest(), "files": files}


def distribution_sources() -> list[Path]:
    """Build/release sources plus human documentation, excluding private inputs and evidence."""
    paths = {ROOT / relative for relative in source_fingerprint()["files"]}
    paths.update(ROOT / name for name in ("README.md", "LICENSE", "THIRD_PARTY_NOTICES.md",
                                         "CONTRIBUTING.md", "CODE_OF_CONDUCT.md", "CHANGELOG.md", ".gitignore"))
    paths.update((ROOT / "docs").glob("*.md"))
    paths.update((ROOT / "LICENSES").glob("*.txt"))
    require(all(path.is_file() and not path.is_symlink() for path in paths),
            "distribution source is missing or symlinked")
    return sorted(paths)


def process(args: list[str], *, timeout: int = 1800,
            stdout=None, stderr=None, quiet: bool = False, env: dict | None = None) -> subprocess.CompletedProcess:
    """Kill the entire process group on timeout, including Lake's Lean children."""
    if not quiet:
        print("+ " + " ".join(args), flush=True)
    child = subprocess.Popen(args, cwd=ROOT, env=ENV if env is None else env, start_new_session=True,
                             stdout=stdout or subprocess.PIPE,
                             stderr=subprocess.PIPE if stderr is None else stderr)
    try:
        output, errors = child.communicate(timeout=timeout)
    except BaseException:
        if child.poll() is None:
            os.killpg(child.pid, signal.SIGKILL)
        child.communicate()
        raise
    return subprocess.CompletedProcess(args, child.returncode,
                                       output.decode(errors="replace") if output else "",
                                       errors.decode(errors="replace") if errors else "")


def checked(args: list[str], *, timeout: int = 1800, stdout=None, stderr=None) -> subprocess.CompletedProcess:
    result = process(args, timeout=timeout, stdout=stdout, stderr=stderr)
    if result.stdout:
        print(result.stdout, end="" if result.stdout.endswith("\n") else "\n", flush=True)
    require(result.returncode == 0,
            f"command exited {result.returncode}: {' '.join(args)}\n{result.stderr[-5000:]}")
    if result.stderr:
        print(result.stderr, end="" if result.stderr.endswith("\n") else "\n", flush=True)
    return result


def lean_code(text: str) -> str:
    """Remove nested comments, strings, and character literals before checking tokens."""
    result: list[str] = []
    index = 0
    depth = 0
    string = False
    while index < len(text):
        if depth:
            if text.startswith("/-", index):
                depth += 1
                index += 2
            elif text.startswith("-/", index):
                depth -= 1
                index += 2
            else:
                result.append("\n" if text[index] == "\n" else " ")
                index += 1
        elif string:
            if text[index] == "\\":
                index += 2
            elif text[index] == '"':
                string = False
                index += 1
            else:
                result.append("\n" if text[index] == "\n" else " ")
                index += 1
        elif text.startswith("/-", index):
            depth = 1
            result.append(" ")
            index += 2
        elif text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end == -1 else end
        elif text[index] == "'" and (literal := CHAR_LITERAL.match(text, index)) is not None:
            result.append(" " * len(literal.group()))
            index = literal.end()
        elif text[index] == '"':
            string = True
            result.append(" ")
            index += 1
        else:
            result.append(text[index])
            index += 1
    require(depth == 0 and not string, "unterminated Lean comment or string")
    return "".join(result)


def lean_imports(code: str) -> list[str]:
    """Read import declarations, including Lean 4.36's `import all` modifier."""
    names: list[str] = []
    for match in re.finditer(r"(?m)^\s*(?:(?:public|meta)\s+)*import[ \t]+(?:all[ \t]+)?([^\n]+)", code):
        for name in match.group(1).split():
            require(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name) is not None,
                    f"unsupported import syntax: {name}")
            names.append(name)
    return names


def audit_lean_source(source: Path) -> str:
    """Audit one source without implying whole-project import coverage."""
    text = source.read_text()
    require(text.splitlines()[:1] == ["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree."],
            f"missing project copyright header: {source.relative_to(ROOT)}")
    code = lean_code(text)
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|ofReduceBool|unsafe|partial|implemented_by|extern)\b")
    # These fully qualified imported enum constructors are declaration metadata,
    # rather than unsafe/partial declaration modifiers. All other occurrences
    # remain forbidden; independent inventory checking also audits safety flags.
    scan_code = re.sub(r"\bLean\.DefinitionSafety\.(?:unsafe|partial)\b", "definition_safety_tag", code)
    match = forbidden.search(scan_code)
    require(match is None, f"forbidden proof token in {source.relative_to(ROOT)}: "
            f"{match.group() if match else ''}")
    return code


def source_audit(sources: list[Path], *, quiet: bool = False) -> None:
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
            "this project requires the pinned Lean 4.36.0 toolchain")
    config = (ROOT / "lakefile.toml").read_text()
    require("[leanOptions]" in config, "required Lean options missing")
    options = config.split("[leanOptions]", 1)[1].split("\n[", 1)[0]
    require(re.search(r"(?m)^autoImplicit\s*=\s*false\s*$", options) is not None
            and re.search(r"(?m)^warningAsError\s*=\s*true\s*$", options) is not None,
            "implicit variables must be disabled and warnings must be errors")
    modules: dict[str, str] = {}
    for source in sources:
        modules[module_name(source)] = audit_lean_source(source)
    require({"ProvenChance", "Stochastic", "StochasticTests", "StochasticTools.Export", "Main", "RuntimeTests"} <= set(modules),
            "required project root modules are missing")
    reachable: set[str] = set()
    pending = ["ProvenChance", "StochasticTests", "StochasticTools.Export", "Main", "RuntimeTests"]
    while pending:
        module = pending.pop()
        if module in reachable:
            continue
        reachable.add(module)
        pending.extend(name for name in lean_imports(modules[module]) if name in modules)
    missing = set(modules) - reachable
    require(not missing, f"modules omitted from library roots and axiom audit: {sorted(missing)}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
    require(mathlib["rev"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
            "mathlib differs from the pinned Lean 4.36 revision")
    required = {"floatlib": "7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c",
                "PolyFun": "763245b3e84f3d96ba7e21da209ed96aea555b2d"}
    actual = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(all(actual.get(name) == revision for name, revision in required.items()),
            "FloatLib or PolyFun differs from its reviewed pinned revision")
    require(all(re.fullmatch(r"[0-9a-f]{40}", package["rev"]) for package in manifest["packages"]),
            "a dependency is not locked to a commit")
    if not quiet:
        print(f"SOURCE AUDIT: {len(sources)} project modules contain no unfinished proofs or custom axioms",
              flush=True)


def dependency_checkout(directory: Path, revision: str) -> None:
    """Require the pinned commit and an unmodified tracked source checkout."""
    head = process(["git", "-C", str(directory), "rev-parse", "HEAD"], timeout=60, quiet=True)
    require(head.returncode == 0 and head.stdout.strip() == revision,
            f"dependency checkout differs from its pinned commit: {directory.name}")
    status = process(["git", "-C", str(directory), "status", "--porcelain=v1",
                      "--untracked-files=all", "--", "*.lean", "lakefile.*",
                      "lake-manifest.json", "lean-toolchain"], timeout=60, quiet=True)
    require(status.returncode == 0 and not status.stdout,
            f"dependency source checkout is modified or contains untracked source: {directory.name}")


def dependency_integrity() -> dict[str, str]:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    revisions: dict[str, str] = {}
    for package in manifest["packages"]:
        name, revision = package["name"].strip("«»"), package["rev"]
        require(package["type"] == "git", "release dependencies must be pinned Git packages")
        dependency_checkout(ROOT / ".lake/packages" / name, revision)
        revisions[name] = revision
    print(f"DEPENDENCY INTEGRITY: {len(revisions)} pinned, unmodified source checkouts", flush=True)
    return revisions
