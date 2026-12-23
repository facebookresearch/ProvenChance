# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Print every current frozen declaration type from the certified Lean environment."""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from verification import (ROOT, ENV, compiled_module_fingerprint, module_name, package_version,
                          project_sources, require, sha256, source_fingerprint)


INSPECTOR = '''elab "#review_type " declaration:str : command => do
  let parsed ← match Lean.Json.parse declaration.getString with
    | .ok value => pure value
    | .error reason => throwError "invalid declaration name: {reason}"
  let parts ← match parsed.getArr? with
    | .ok value => pure value
    | .error reason => throwError "invalid structural name: {reason}"
  let mut name := Lean.Name.anonymous
  for part in parts do
    match part.getObjValAs? String "str" with
    | .ok text => name := Lean.Name.str name text
    | .error _ =>
      match part.getObjValAs? Nat "num" with
      | .ok number => name := Lean.Name.num name number
      | .error reason => throwError "invalid name component: {reason}"
  unless (← Lean.getEnv).contains name do
    throwError "statement packet: declaration missing: {name}"
  let info ← Lean.getConstInfo name
  Lean.logInfoAt declaration m!"checked declaration: {name}"
  Lean.logInfoAt declaration (.signature info.name)

'''


def command(parts: list[dict]) -> str:
    return "#review_type " + json.dumps(json.dumps(parts, ensure_ascii=False), ensure_ascii=False)


def main() -> None:
    current = source_fingerprint()
    certification = json.loads((ROOT / "docs/CERTIFICATION.json").read_text())
    require(certification.get("status") == "passed" and certification.get("source_fingerprint") == current,
            "current complete certification is required before printing statements")
    modules = [module_name(path) for path in project_sources()]
    parts = compiled_module_fingerprint(modules)
    require(certification["compiled_module_parts_sha256"] == parts,
            "compiled modules differ from their current certificate")
    library = next(group for group in certification["groups"] if group["name"] == "library-and-proof-tests")
    inventory_path = ROOT / ".lake/certification/library-and-proof-tests.inventory.json"
    require(sha256(inventory_path) == library["inventory_sha256"], "current ownership inventory changed")
    inventory = json.loads(inventory_path.read_text())
    owned = {entry["name"]: entry for entry in inventory["declarations"]}
    amendments = json.loads((ROOT / "scripts/contracts-release-review-amendments.json").read_text())["amendments"]
    names, baseline_by_name = [], {}
    for baseline in library["reviewed_contracts"]["baselines"]:
        filename = baseline["baseline"]
        original = json.loads((ROOT / "scripts" / filename).read_text())["snapshot"]
        snapshot = amendments[filename]["snapshot"] if filename in amendments else original
        require(len(snapshot["headlines"]) == baseline["headlines"], "protected statement count differs")
        for name in snapshot["headlines"]:
            require(name in owned and name not in baseline_by_name, "missing or repeated frozen declaration")
            names.append(name)
            baseline_by_name[name] = filename
    require(len(names) == library["reviewed_contracts"]["reviewed_headlines"],
            "complete frozen statement coverage is required")
    # Frozen CLI definitions need their owning modules even when those modules
    # are not re-exported by ProvenChance's library entry point.
    extra_imports = sorted({owned[name]["module"] for name in names
                            if owned[name]["module"] != "ProvenChance"})
    header = ("-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.\nimport ProvenChance\n"
              + "".join("import " + owner + "\n" for owner in extra_imports) + "\n" + INSPECTOR)
    directory = Path(tempfile.mkdtemp(prefix="statement-packet-", dir=ROOT / ".lake"))
    source = directory / "Statements.lean"
    source.write_text(header + "\n".join(command(owned[name]["name_parts"]) for name in names) + "\n")
    arguments = ["lake", "env", "lean", "--threads=1", "-DautoImplicit=false", "-DwarningAsError=true"]
    result = subprocess.run([*arguments, str(source)], cwd=ROOT, env=ENV, text=True,
                            capture_output=True, timeout=1200)
    (directory / "stdout.log").write_text(result.stdout)
    (directory / "stderr.log").write_text(result.stderr)
    require(result.returncode == 0 and not result.stderr.strip(),
            "strict Lean statement printing failed: " + result.stdout[-2000:] + result.stderr[-2000:])
    require(result.stdout.count("checked declaration: ") == len(names)
            and all("checked declaration: " + name in result.stdout for name in names),
            "the actual statement transcript omits a requested declaration")
    missing = directory / "Missing.lean"
    missing.write_text(header + command([{"str": "ProvenChanceStatementPacketMissingDeclaration"}]) + "\n")
    control = subprocess.run([*arguments, str(missing)], cwd=ROOT, env=ENV, text=True,
                             capture_output=True, timeout=120)
    (directory / "missing.stdout.log").write_text(control.stdout)
    (directory / "missing.stderr.log").write_text(control.stderr)
    require(control.returncode != 0 and "statement packet: declaration missing:" in control.stdout,
            "missing-name control was not rejected by the strict inspector")
    path = ROOT / "docs/HEADLINE_STATEMENTS.md"
    if path.exists():
        shutil.copyfile(path, directory / "previous-HEADLINE_STATEMENTS.md")
        require(sha256(path) == sha256(directory / "previous-HEADLINE_STATEMENTS.md"),
                "predecessor statement packet preservation differs")
    written = certification["written_library_theorems"]
    count = written["source_authored_theorem_commands"]
    environment_count = library["reviewed_contracts"]["named_public_library_theorems"]
    lines = ["<!-- # (c) Meta Platforms, Inc. and affiliates. -->", "# Frozen declaration type packet", "",
             f"ProvenChance **{package_version()}**, Lean **4.36.0**, source fingerprint `{current['sha256']}`.", "",
             f"The library contains **{count:,} written theorem/lemma commands**, including private commands.",
             f"The export separately contains **{environment_count:,} named public library theorem declarations**,",
             "including compiler-generated equations, helper proofs and constructor facts. These are different counting units.", "",
             f"All **{len(names):,} distinct frozen heads** are printed below with their actual source owners.",
             "The thirteen predecessor contract files remain unchanged; exact release-review amendments are recorded separately.",
             "The research baseline also protects every added named public theorem and public CLI definition.", "",
             "The transcript comes from strict Lean environment lookup. Missing names are rejected in a separate control.",
             "Canonical theorem types and reachable model bodies are protected by the JSON contracts.",
             "Freezing a statement guards against later regressions; it does not show that the statement expresses the intended algorithm.",
             "Independent human mathematical or originality approval has not been recorded.", "",
             "| Baseline | Declaration and actual source owner |", "| --- | --- |"]
    for name in names:
        relative = owned[name]["module"].replace(".", "/") + ".lean"
        require((ROOT / relative).is_file(), "printed source owner is missing")
        lines.append(f"| {baseline_by_name[name]} | [{name}](../{relative}) |")
    lines += ["", "```text", result.stdout.strip(), "```", ""]
    require(current == source_fingerprint() and parts == compiled_module_fingerprint(modules),
            "certified inputs changed during statement printing")
    path.write_text("\n".join(lines))
    record = {"schema_version": 1, "status": "passed", "source_fingerprint": current,
              "program_version": package_version(), "protected_heads": len(names),
              "written_library_theorems": written, "named_public_library_theorems": environment_count,
              "actual_exit_code": result.returncode, "missing_name_control_exit_code": control.returncode,
              "missing_name_rejected": True, "probe_source_sha256": sha256(source),
              "stdout_sha256": sha256(directory / "stdout.log"),
              "stderr_sha256": sha256(directory / "stderr.log"), "packet_sha256": sha256(path),
              "inventory_sha256": sha256(inventory_path),
              "scope": "Actual strict Lean environment type printing for every current frozen head; canonical model bodies remain in the contracts. This is a review aid, not independent expert approval."}
    (ROOT / "docs/STATEMENT_PACKET.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    (directory / "COMPLETION.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(f"STATEMENT PACKET PASS: {len(names)} frozen heads; {count} written library theorem commands", flush=True)


if __name__ == "__main__":
    main()
