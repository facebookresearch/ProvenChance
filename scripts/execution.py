#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Common strict checking of generated, source-bound native execution proofs."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import stat
import tempfile

from certify import WORK, check_kernel, coverage, toolchain_prefix
from nanoda import verify_binary as verify_nanoda_binary
from evidence import EvidenceBuilder
from verification import ENV, ROOT, audit_lean_source, process, require, sha256, source_fingerprint


def _open_native_input(path: Path):
    """Allow ordinary external filenames while refusing a substituted symlink."""
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(stat.S_ISREG(os.fstat(descriptor).st_mode), "native input must be a regular file")
        return os.fdopen(descriptor, "rb")
    except BaseException:
        os.close(descriptor)
        raise


def _native_input_digest(path: Path) -> str:
    import hashlib
    digest = hashlib.sha256()
    with _open_native_input(path) as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def capture_native_inputs(label: str, *, input_path: Path | None = None,
                          executables: tuple[str, ...] = ("provenchance", "stochastic_export")) -> dict:
    """Freeze actual native-run inputs before execution, separately from logical proofs.

    Generated Lean fixtures also use ``certify_sources`` without running a native
    executable. Only native witness runners call this function. External data is
    copied into the evidence directory so an offline bundle contains its bytes.
    """
    require(bool(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", label)), "invalid native evidence label")
    require("provenchance" in executables and len(set(executables)) == len(executables)
            and set(executables) <= {"provenchance", "stochastic_export"}, "invalid native executable set")
    fingerprint = source_fingerprint()
    builder = EvidenceBuilder(ROOT)
    binaries = {name: builder.hash(".lake/build/bin/" + name) for name in executables}
    captured = {"source_fingerprint": fingerprint, "native_executables_sha256": binaries,
                "native_executable_sha256": binaries["provenchance"]}
    if input_path is not None:
        WORK.mkdir(parents=True, exist_ok=True)
        require(not WORK.is_symlink(), "native evidence directory must not be a symlink")
        destination = WORK / (label + ".input.txt")
        require(not destination.is_symlink(), "native input snapshot must not be a symlink")
        original_digest = _native_input_digest(input_path)
        descriptor, temporary_name = tempfile.mkstemp(prefix=label + ".input-", dir=WORK)
        temporary = Path(temporary_name)
        try:
            with os.fdopen(descriptor, "wb") as output, _open_native_input(input_path) as source:
                shutil.copyfileobj(source, output, length=1024 * 1024)
            relative = temporary.relative_to(ROOT).as_posix()
            require(builder.hash(relative) == original_digest == _native_input_digest(input_path),
                    "native input changed while capturing its bytes")
            require(not destination.is_symlink(), "native input snapshot must not be a symlink")
            temporary.replace(destination)
        finally:
            temporary.unlink(missing_ok=True)
        captured.update(input_path=destination.relative_to(ROOT).as_posix(), input_sha256=original_digest)
    require(source_fingerprint() == fingerprint, "source changed while capturing native inputs")
    return captured


def check_native_inputs(captured: dict, trace_path: Path, trace_digest: str, *,
                        input_path: Path | None = None) -> None:
    """Reject a run whose source, binaries, data or captured trace changed."""
    require(source_fingerprint() == captured["source_fingerprint"],
            "source changed during native execution certification")
    builder = EvidenceBuilder(ROOT)
    require(all(builder.hash(".lake/build/bin/" + name) == digest
                for name, digest in captured["native_executables_sha256"].items()),
            "native executable changed during certification")
    require(builder.hash(trace_path.relative_to(ROOT).as_posix()) == trace_digest,
            "native trace changed during certification")
    require((input_path is not None) == ("input_path" in captured), "native input binding is incomplete")
    if input_path is not None:
        require(_native_input_digest(input_path) == captured["input_sha256"]
                and builder.hash(captured["input_path"]) == captured["input_sha256"],
                "native input changed during certification")


def write_native_record(record: dict) -> dict:
    """Atomically preserve a native witness's exact returned metadata."""
    label = record.get("label")
    require(isinstance(label, str) and bool(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", label)),
            "invalid native record label")
    require(record.get("nanoda") == "passed" and record.get("lean_kernel") == "passed"
            and record.get("source_fingerprint") == source_fingerprint()
            and isinstance(record.get("native_executable_sha256"), str),
            "native record is incomplete or stale")
    WORK.mkdir(parents=True, exist_ok=True)
    require(not WORK.is_symlink(), "native evidence directory must not be a symlink")
    destination = WORK / (label + ".record.json")
    require(not destination.is_symlink(), "native record must not be a symlink")
    descriptor, temporary_name = tempfile.mkstemp(prefix=label + ".record-", dir=WORK)
    temporary = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8") as stream:
            json.dump(record, stream, sort_keys=True, indent=2)
            stream.write("\n")
        require(not destination.is_symlink(), "native record must not be a symlink")
        temporary.replace(destination)
    finally:
        temporary.unlink(missing_ok=True)
    return record


def run(args, *, env=None, stdout=None, success=True):
    result = process(args, env=env, stdout=stdout, timeout=1200)
    if success:
        require(result.returncode == 0,
                f"execution proof command failed (exit {result.returncode}): {' '.join(args)}\n"
                f"{result.stdout[-3000:]}{result.stderr[-5000:]}")
    return result


def certify_source(source_text: str, module: str, label: str, negatives: dict[str, str]) -> dict:
    return certify_sources({module: source_text}, module, label, negatives)


def false_claim_diagnostic(failure: str, control: str) -> bool:
    """A broken import, type, reduction or resource limit is not a tampering test.

    The negative declaration must reach an actual false equality or False
    goal. Accepting arbitrary compiler errors would permit a missing helper
    or a stuck decision procedure to masquerade as a rejected forged result.
    """
    unrelated = ("Unknown constant", "Unknown identifier", "unknownIdentifier", "Application type mismatch",
                 "failed to synthesize", "Expected type must not contain free variables",
                 "failed to reduce", "maximum recursion depth", "maximum number of heartbeats",
                 "failed to import", "object file", "unexpected token")
    if any(token in failure for token in unrelated):
        return False
    return ("Tactic `rfl` failed" in failure or
            ("Tactic `decide` proved that the proposition" in failure and "is false" in failure) or
            (control in {"altered_variance", "altered_statistical_bound"}
             and "unsolved goals" in failure and "⊢ False" in failure))


def certify_sources(sources: dict[str, str], module: str, label: str, negatives: dict[str, str]) -> dict:
    """Check every generated module, in dependency order, in separate Lean processes.

    All modules are explicit ownership roots in both provenance comparisons
    and the independent export. Imported helper proofs are never omitted
    from the private declaration inventory or source binding.
    """
    require(bool(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", label)),
            "invalid execution evidence label")
    require(bool(sources) and module in sources and list(sources)[-1] == module,
            "the final generated module must be the execution proof root")
    require(all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) for name in sources),
            "invalid generated module name")
    allowed = {"altered_output", "altered_generator_state", "altered_source_words", "altered_query_cost",
               "altered_operation_count", "altered_variance", "altered_statistical_bound",
               "altered_bound_application_flag", "altered_vacuous_interval_flag"}
    require("altered_output" in negatives and len(negatives) >= 2 and set(negatives) <= allowed,
            "missing or unrecognized execution negative controls")
    WORK.mkdir(parents=True, exist_ok=True)
    prefix = toolchain_prefix()
    _, independent_pins = verify_nanoda_binary()
    exporter = str(ROOT / ".lake/build/bin/stochastic_export")
    exporter_hash = EvidenceBuilder(ROOT).hash(".lake/build/bin/stochastic_export")
    module_names = list(sources)
    source_paths = {}
    archive_paths = {}
    source_hashes = {}
    oleans = []
    for name, source_text in sources.items():
        source = WORK / f"{name}.lean"
        require(not source.is_symlink(), "generated execution source must not be a symlink")
        source.write_text(source_text)
        audit_lean_source(source)
        archive = WORK / (f"{label}.execution.lean" if name == module else
                          f"{label}.execution.{name}.lean")
        require(not archive.is_symlink(), "archived execution source must not be a symlink")
        archive.write_text(source_text)
        archive_paths[name] = archive
        source_paths[name] = source
        source_hashes[name] = sha256(source)
    search = run(["lake", "env", "printenv", "LEAN_PATH"]).stdout.strip()
    require(search, "empty Lean search path for execution proof")
    env = {**ENV, "LEAN_PATH": search + ":" + str(WORK)}
    options = ["--threads=1", "-DautoImplicit=false", "-DwarningAsError=true"]
    for name in module_names:
        parts = [WORK / f"{name}.olean", WORK / f"{name}.olean.private", WORK / f"{name}.olean.server"]
        for path in parts:
            if path.exists():
                path.unlink()
        compiled = run([str(prefix / "bin/lean"), *options, str(source_paths[name]), "-o", str(parts[0])], env=env)
        require(not compiled.stdout.strip() and not compiled.stderr.strip(), "execution proof produced warnings")
        require(all(path.exists() for path in parts), "incomplete execution proof module data")
        oleans.extend(parts)
    compiled_hashes = {path.name: sha256(path) for path in oleans}
    compiled_evidence = {}
    for path in oleans:
        archive = WORK/f"{label}.execution.{path.name}"
        require(not archive.is_symlink(), "archived execution module must not be a symlink")
        shutil.copyfile(path, archive)
        require(sha256(archive) == compiled_hashes[path.name], "execution module changed while archiving")
        compiled_evidence[path.name] = {"path": archive.relative_to(ROOT).as_posix(),
                                       "sha256": compiled_hashes[path.name]}
    export_path = WORK / f"{label}.execution.ndjson"
    inventory_path = WORK / f"{label}.execution.inventory.json"
    with export_path.open("wb") as stream:
        run([exporter, str(inventory_path), *module_names], env=env, stdout=stream)
    inventory = json.loads(inventory_path.read_text())
    inventory_hash = sha256(inventory_path)
    export_hash = sha256(export_path)
    require(set(inventory["modules"]) == set(module_names) and
            len(inventory["modules"]) == len(module_names), "generated helper module ownership is incomplete")
    count = coverage(export_path, inventory)
    correspondence_path = WORK / f"{label}.execution.correspondence.json"
    run([exporter, "--compare", str(export_path), str(correspondence_path), *module_names], env=env)
    correspondence = json.loads(correspondence_path.read_text())
    correspondence_hash = sha256(correspondence_path)
    require(correspondence.get("passed") is True and correspondence.get("topological_graph_checked") is True
            and correspondence.get("source_expression_provenance_checked") is True
            and correspondence.get("separate_export_expression_provenance_checked") is True
            and correspondence["owned_declarations"] == count["logical_declarations"],
            "execution proof source/export coverage mismatch")
    check_kernel(export_path, f"{label}-execution-proof")
    paranoid = prefix / "bin/leanchecker-paranoid"
    paranoid_hash = sha256(paranoid)
    positive = run([str(paranoid), "--silent", "--from-export", str(export_path)])
    paranoid_log = WORK/f"{label}-execution-proof.paranoid.log"
    paranoid_log.write_text(positive.stdout + positive.stderr)
    paranoid_receipt = WORK/f"{label}-execution-proof.paranoid.receipt.json"
    paranoid_receipt.write_text(json.dumps({"schema_version": 1, "checker": "leanchecker-paranoid",
        "exit_code": positive.returncode, "export_sha256": export_hash, "binary_sha256": paranoid_hash,
        "diagnostic_sha256": sha256(paranoid_log)}, indent=2, sort_keys=True)+"\n")
    checker_paths = {"nanoda_config": WORK/f"{label}-execution-proof.nanoda.json",
                     "nanoda_diagnostic": WORK/f"{label}-execution-proof.nanoda.log",
                     "nanoda_receipt": WORK/f"{label}-execution-proof.nanoda.receipt.json",
                     "paranoid_diagnostic": paranoid_log, "paranoid_receipt": paranoid_receipt}
    checker_evidence = {name: {"path": path.relative_to(ROOT).as_posix(), "sha256": sha256(path)}
                        for name, path in checker_paths.items()}
    negative_evidence = {}
    for control, text in negatives.items():
        bad_source = WORK / f"{module}Bad.lean"
        bad_source.write_text(text)
        audit_lean_source(bad_source)
        rejected = run([str(prefix / "bin/lean"), *options, str(bad_source)], env=env, success=False)
        failure = rejected.stdout + rejected.stderr
        archived_bad = WORK/f"{label}.{control}.negative.lean"
        diagnostic = WORK/f"{label}.{control}.negative.log"
        archived_bad.write_text(text)
        diagnostic.write_text(failure)
        require(rejected.returncode != 0 and false_claim_diagnostic(failure, control),
                f"{control} was not rejected as an invalid execution proof")
        negative_evidence[control] = {"source": archived_bad.relative_to(ROOT).as_posix(),
                                     "source_sha256": sha256(archived_bad),
                                     "diagnostic": diagnostic.relative_to(ROOT).as_posix(),
                                     "diagnostic_sha256": sha256(diagnostic)}
    require(independent_pins == verify_nanoda_binary()[1], "independent checker changed during execution checking")
    require(source_hashes == {name: sha256(path) for name, path in source_paths.items()},
            "generated execution proof source changed during checking")
    require(source_hashes == {name: sha256(path) for name, path in archive_paths.items()},
            "archived execution proof source changed during checking")
    require(compiled_hashes == {path.name: sha256(path) for path in oleans} and
            export_hash == sha256(export_path), "execution proof module or export changed during checking")
    require(all(entry["sha256"] == sha256(ROOT/entry["path"]) for entry in compiled_evidence.values()),
            "archived compiled execution module changed during checking")
    require(inventory_hash == sha256(inventory_path) and correspondence_hash == sha256(correspondence_path),
            "execution proof ownership or correspondence evidence changed during checking")
    require(paranoid_hash == sha256(paranoid)
            and all(entry["sha256"] == sha256(ROOT/entry["path"]) for entry in checker_evidence.values()),
            "execution checker binary or evidence changed during checking")
    require(exporter_hash == EvidenceBuilder(ROOT).hash(".lake/build/bin/stochastic_export"),
            "execution exporter changed during checking")
    require(all(entry["source_sha256"] == sha256(ROOT/entry["source"])
                and entry["diagnostic_sha256"] == sha256(ROOT/entry["diagnostic"])
                for entry in negative_evidence.values()), "negative execution evidence changed during checking")
    return {"lean_source_sha256": source_hashes[module], "generated_module_sources_sha256": source_hashes,
            "exporter_sha256": exporter_hash,
            "export_sha256": export_hash,
            "inventory_sha256": inventory_hash, "correspondence_sha256": correspondence_hash,
            "logical_declarations": count["logical_declarations"],
            "compiled_module_parts_sha256": compiled_hashes,
            "compiled_module_part_evidence": compiled_evidence,
            "checker_evidence": checker_evidence,
            "source_export_correspondence": correspondence, "nanoda": "passed", "lean_kernel": "passed",
            "independent_checker_pins": independent_pins,
            "negative_control_evidence": negative_evidence,
            **{f"{control}_rejected": True for control in negatives}}
