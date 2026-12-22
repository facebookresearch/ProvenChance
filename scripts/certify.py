#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independently check all project logical declarations, including private ones.

Lean's generated unsafe/partial compiler implementations are outside its logical
kernel. They are inventoried, never relabeled as safe, and accepted only under
specific generated-name patterns with an independently checked logical parent.
"""

from __future__ import annotations

from datetime import datetime, timezone
from functools import lru_cache
import json
from pathlib import Path
import platform
import re
import shutil
import sys
import tempfile

from contracts import ExportGraph, verify_export
from checkers import verify_current_toolchain
from nanoda import VERSION as NANODA_VERSION, verify_binary as verify_nanoda_binary
from source_theorems import inventory as source_theorem_inventory

from verification import (ROOT, ENV, checked, compiled_module_fingerprint, module_name, process, project_sources,
                          require, sha256, source_audit, source_fingerprint)

LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
WORK = ROOT / ".lake" / "certification"


@lru_cache(maxsize=1)
def toolchain_prefix() -> Path:
    result = process(["lake", "env", "lean", "--print-prefix"], quiet=True)
    require(result.returncode == 0 and bool(result.stdout.strip()), "cannot locate pinned toolchain")
    return Path(result.stdout.strip())


@lru_cache(maxsize=1)
def exporter_environment() -> dict[str, str]:
    """Obtain Lake's environment, then release Lake before importing proofs.

    Lake keeps its workspace resident while waiting for `lake env` children.
    Capture the environment privately; its values are never written to evidence.
    """
    result = process(["lake", "env", sys.executable, "-c",
                      "import json, os; print(json.dumps(dict(os.environ)))"], quiet=True)
    require(result.returncode == 0, "cannot obtain the pinned exporter's environment")
    try:
        environment = json.loads(result.stdout)
    except (ValueError, TypeError) as error:
        raise RuntimeError("invalid exporter environment response") from error
    require(isinstance(environment, dict)
            and all(isinstance(key, str) and isinstance(value, str)
                    for key, value in environment.items())
            and bool(environment.get("LEAN_PATH"))
            and bool(environment.get("LEAN_SYSROOT")), "incomplete exporter environment")
    return environment


def export(modules: list[str], label: str) -> tuple[Path, dict]:
    inventory = WORK / f"{label}.inventory.json"
    output = WORK / f"{label}.ndjson"
    with output.open("wb") as stream:
        result = process([str(ROOT / ".lake/build/bin/stochastic_export"),
                          "--priority-modules", str(ROOT / "scripts/export-module-priority.json"),
                          str(inventory)] + modules, stdout=stream, env=exporter_environment())
    require(result.returncode == 0,
            f"export failed for {label}: {result.stderr[-5000:]}")
    if result.stderr:
        print(result.stderr, end="" if result.stderr.endswith("\n") else "\n", flush=True)
    data = json.loads(inventory.read_text())
    require(data.get("schema_version") == 2, "unknown inventory schema")
    require(data["modules"] == modules, f"wrong module inventory for {label}")
    return output, data


def coverage(path: Path, inventory: dict) -> dict:
    names = {0: ""}
    name_parts = {0: []}
    declarations: dict[int, str] = {}
    axioms: set[str] = set()
    metadata = None
    for line_number, line in enumerate(path.open(), 1):
        entry = json.loads(line)
        if "meta" in entry:
            require(line_number == 1 and metadata is None, "misplaced export metadata")
            metadata = entry["meta"]
        if "in" in entry:
            index = entry["in"]
            node = entry.get("str", entry.get("num"))
            require(index not in names and node["pre"] in names, "invalid export name table")
            parent = names[node["pre"]]
            names[index] = parent + ("." if parent else "") + str(node.get("str", node.get("i")))
            component = {"str": node["str"]} if "str" in node else {"num": node["i"]}
            name_parts[index] = name_parts[node["pre"]] + [component]
        constants: list[tuple[str, dict]] = []
        for kind in ("def", "thm", "opaque", "axiom", "quot"):
            if kind in entry:
                constants.append((kind, entry[kind]))
        if "inductive" in entry:
            group = entry["inductive"]
            for kind in ("types", "ctors", "recs"):
                constants.extend((kind, value) for value in group[kind])
        for kind, value in constants:
            index = value["name"]
            require(index in names and index not in declarations,
                    f"duplicate or unnamed declaration in {path.name}")
            require(not value.get("isUnsafe", False), "unsafe declaration in logical export")
            if kind == "def":
                require(value["safety"] == "safe", "nonlogical definition in logical export")
            declarations[index] = kind
            if kind == "axiom":
                require(name_parts[index] in [[{"str": "propext"}],
                        [{"str": "Classical"}, {"str": "choice"}],
                        [{"str": "Quot"}, {"str": "sound"}]],
                        f"unpermitted exported axiom: {names[index]}")
                axioms.add(names[index])
    require(metadata is not None, "missing export metadata")
    require(metadata["lean"] == {"githash": LEAN_COMMIT, "version": "4.36.0"},
            "export was not produced by the pinned Lean compiler")
    require(metadata["format"]["version"] == "3.1.0", "unsupported export format")
    require(axioms <= ALLOWED_AXIOMS, f"unpermitted exported axioms: {sorted(axioms - ALLOWED_AXIOMS)}")
    expected = inventory["declarations"]
    require(len({value["id"] for value in expected}) == len(expected), "duplicate inventory roots")
    logical_parts = {json.dumps(value["name_parts"], sort_keys=True): value for value in expected}
    modules = set(inventory["modules"])
    for value in expected:
        require(value["module"] in modules and not value["unsafe"], "invalid logical inventory")
        require(value["id"] in declarations and name_parts[value["id"]] == value["name_parts"],
                f"missing logical declaration: {value['name']}")
    helpers = inventory["compiler_helpers"]
    for value in helpers:
        name = value["name"]
        parts = value["name_parts"]
        require(value["module"] in modules and value["kind"] == "definition",
                f"unexpected compiler-only declaration: {name}")
        if value["unsafe"] and not value["partial"] and parts[-2:] == [{"str": "ctorIdx"}, {"str": "_impl"}]:
            pass
        elif value["partial"] and not value["unsafe"] and re.fullmatch(r"_unsafe_rec(?:_\d+)?", parts[-1].get("str", "")):
            pass
        else:
            raise RuntimeError(f"unreviewed nonlogical declaration: {name}")
        parent = logical_parts.get(json.dumps(parts[:-1], sort_keys=True))
        require(parent is not None and parent["module"] == value["module"],
                f"compiler helper has no checked logical parent: {name}")
    return {"logical_declarations": len(expected), "dependency_closure_declarations": len(declarations),
            "compiler_helpers": helpers, "export_sha256": sha256(path),
            "inventory_sha256": sha256(path.with_suffix(".inventory.json")),
            "axioms": sorted(axioms)}


def compare_source(path: Path, modules: list[str], label: str, *, expected_success: bool = True) -> dict:
    report = WORK / f"{label}.correspondence.json"
    if report.exists():
        report.unlink()
    result = process([str(ROOT / ".lake/build/bin/stochastic_export"),
                      "--compare", str(path), str(report)] + modules, timeout=1200,
                     env=exporter_environment())
    (WORK / f"{label}.correspondence.log").write_text(result.stdout + result.stderr)
    if not expected_success:
        require(result.returncode != 0 and not report.exists(),
                "source comparison accepted a different source declaration")
        require("source/export declaration mismatch:" in result.stderr,
                f"correspondence negative control failed for another reason: {result.stderr[-2000:]}")
        return {"different_valid_statement_rejected": True}
    require(result.returncode == 0 and report.exists(),
            f"source/export comparison failed for {label}: {result.stderr[-4000:]}")
    data = json.loads(report.read_text())
    require(data.get("schema_version") == 1 and data.get("passed") is True
            and data.get("topological_graph_checked") is True
            and data.get("source_expression_provenance_checked") is True
            and data.get("separate_export_expression_provenance_checked") is True
            and data.get("modules") == modules, "invalid correspondence report")
    print(f"SOURCE/EXPORT PASS: {label}; {data['dependency_closure_declarations']} declarations", flush=True)
    return {**data, "report_sha256": sha256(report)}


def check_kernel(path: Path, label: str, *, expected_success: bool = True) -> str:
    verify_current_toolchain(toolchain_prefix())
    kernel, _ = verify_nanoda_binary()
    policy = json.loads((ROOT / "scripts/nanoda.json").read_text())
    require(set(policy) == {"permitted_axioms", "unpermitted_axiom_hard_error", "unsafe_permit_all_axioms",
                            "nat_extension", "string_extension", "num_threads", "print_success_message"}
            and set(policy["permitted_axioms"]) == ALLOWED_AXIOMS
            and len(policy["permitted_axioms"]) == 3
            and policy["unpermitted_axiom_hard_error"] is True
            and policy["unsafe_permit_all_axioms"] is False
            and policy["nat_extension"] is True and policy["string_extension"] is True
            and type(policy["num_threads"]) is int and policy["num_threads"] == 1
            and policy["print_success_message"] is False,
            "nanoda policy differs from the pinned verification policy")
    policy["export_file_path"] = str(path)
    config = WORK / f"{label}.nanoda.json"
    config.write_text(json.dumps(policy, indent=2) + "\n")
    inputs = {"export_sha256": sha256(path), "config_sha256": sha256(config),
              "binary_sha256": sha256(kernel)}
    result = process([str(kernel), str(config)], timeout=1200)
    diagnostic = WORK / f"{label}.nanoda.log"
    diagnostic.write_text(result.stdout + result.stderr)
    require(inputs == {"export_sha256": sha256(path), "config_sha256": sha256(config),
                       "binary_sha256": sha256(kernel)},
            "independent checker inputs changed while checking")
    receipt = {"schema_version": 1, "checker": "nanoda", "exit_code": result.returncode,
               "expected_success": expected_success, **inputs, "diagnostic_sha256": sha256(diagnostic)}
    (WORK / f"{label}.nanoda.receipt.json").write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    if expected_success:
        require(result.returncode == 0, f"nanoda rejected {label}:\n{result.stdout[-2000:]}{result.stderr[-4000:]}")
        print(f"NANODA PASS: {label}", flush=True)
    else:
        require(result.returncode != 0, f"nanoda incorrectly accepted negative control {label}")
    return result.stdout + result.stderr


def check_paranoid(path: Path, label: str, *, expected_success: bool = True) -> str:
    """Archive the actual paranoid checker outcome and its immutable inputs."""
    verify_current_toolchain(toolchain_prefix())
    binary=toolchain_prefix()/"bin/leanchecker-paranoid"
    inputs={"export_sha256":sha256(path),"binary_sha256":sha256(binary)}
    result=process([str(binary),"--silent","--from-export",str(path)],timeout=1200)
    diagnostic=WORK/f"{label}.paranoid.log"
    diagnostic.write_text(result.stdout+result.stderr)
    require(inputs=={"export_sha256":sha256(path),"binary_sha256":sha256(binary)},
            "paranoid checker inputs changed while checking")
    receipt={"schema_version":1,"checker":"leanchecker-paranoid","exit_code":result.returncode,
             **inputs,"diagnostic_sha256":sha256(diagnostic)}
    (WORK/f"{label}.paranoid.receipt.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
    require((result.returncode==0)==expected_success,
            f"unexpected paranoid checker result for {label}: {result.stdout[-2000:]}{result.stderr[-4000:]}")
    return result.stdout+result.stderr


def controls() -> dict:
    path, inventory = export(["Stochastic.Program"], "control-valid")
    coverage(path, inventory)
    check_kernel(path, "control-valid")
    check_paranoid(path,"control-valid")
    compare_source(path, ["Stochastic.Program"], "control-valid")
    lines = [json.loads(line) for line in path.open()]
    sort = next(entry["ie"] for entry in lines if "sort" in entry and "ie" in entry)
    target = next(value["id"] for value in inventory["declarations"]
                  if value["name"] == "Stochastic.Program.bind_pure")
    bad_proof = WORK / "control-bad-proof.ndjson"
    changed = False
    with bad_proof.open("w") as output:
        for entry in lines:
            if entry.get("thm", {}).get("name") == target:
                entry = json.loads(json.dumps(entry))
                entry["thm"]["value"] = sort
                changed = True
            output.write(json.dumps(entry, separators=(",", ":")) + "\n")
    require(changed, "negative control did not replace a theorem proof")
    diagnostic = check_kernel(bad_proof, "control-bad-proof", expected_success=False)
    require("type" in diagnostic.lower() or "assertion" in diagnostic.lower(),
            "bad proof failed without a typechecking diagnostic")
    check_paranoid(bad_proof,"control-bad-proof",expected_success=False)
    bad_axiom = WORK / "control-forbidden-axiom.ndjson"
    fresh_name = 1 + max(entry.get("in", 0) for entry in lines)
    marker = "StochasticCertificationForbiddenAxiom"
    with bad_axiom.open("w") as output:
        for entry in lines:
            output.write(json.dumps(entry, separators=(",", ":")) + "\n")
        output.write(json.dumps({"in": fresh_name, "str": {"pre": 0, "str": marker}}) + "\n")
        output.write(json.dumps({"axiom": {"name": fresh_name, "levelParams": [],
                                "type": sort, "isUnsafe": False}}) + "\n")
    diagnostic = check_kernel(bad_axiom, "control-forbidden-axiom", expected_success=False)
    require("axiom" in diagnostic.lower() and marker in diagnostic,
            "forbidden axiom failed without an axiom-policy diagnostic")
    # A well-typed proof of a different statement passes both kernels. It must
    # still be rejected as a certificate of the original source declaration.
    syntax_path, syntax_inventory = export(["Stochastic.Verification.Syntax"], "control-correspondence-valid")
    coverage(syntax_path, syntax_inventory)
    check_kernel(syntax_path,"control-correspondence-valid")
    check_paranoid(syntax_path,"control-correspondence-valid")
    compare_source(syntax_path, ["Stochastic.Verification.Syntax"], "control-correspondence-valid")
    syntax_lines = [json.loads(line) for line in syntax_path.open()]
    roots = {value["name"]: value["id"] for value in syntax_inventory["declarations"]}
    leaf = roots["Stochastic.Verification.Term.compare_complete"]
    replacement = roots["Stochastic.Verification.Term.encoded_injective"]
    original = next(entry["thm"] for entry in syntax_lines if entry.get("thm", {}).get("name") == leaf)
    other = next(entry["thm"] for entry in syntax_lines if entry.get("thm", {}).get("name") == replacement)
    changed_statement = dict(original)
    for field in ("type", "value", "levelParams"):
        changed_statement[field] = other[field]
    different = WORK / "control-different-valid-statement.ndjson"
    with different.open("w") as stream:
        for entry in syntax_lines:
            if entry.get("thm", {}).get("name") != leaf:
                stream.write(json.dumps(entry, separators=(",", ":")) + "\n")
        stream.write(json.dumps({"thm": changed_statement}, separators=(",", ":")) + "\n")
    check_kernel(different, "control-different-valid-statement")
    check_paranoid(different,"control-different-valid-statement")
    compare_source(different, ["Stochastic.Verification.Syntax"], "control-different-valid-statement",
                   expected_success=False)
    source_control_evidence = source_contract_control()
    control_paths=[]
    for label in ["control-valid","control-correspondence-valid","control-different-valid-statement"]:
        control_paths.extend(WORK/(label+suffix) for suffix in
            [".ndjson",".nanoda.json",".nanoda.log",".nanoda.receipt.json",".paranoid.log",".paranoid.receipt.json"])
    for label in ["control-bad-proof","control-forbidden-axiom"]:
        control_paths.extend(WORK/(label+suffix) for suffix in
            [".ndjson",".nanoda.json",".nanoda.log",".nanoda.receipt.json"])
    control_paths.extend(WORK/("control-bad-proof"+suffix) for suffix in [".paranoid.log",".paranoid.receipt.json"])
    for label in ["control-valid","control-correspondence-valid"]:
        control_paths.extend(WORK/(label+suffix) for suffix in [".inventory.json",".correspondence.json",".correspondence.log"])
    control_paths.append(WORK/"control-different-valid-statement.correspondence.log")
    kernel_control_evidence={}
    for artifact in control_paths:
        require(artifact.is_file() and not artifact.is_symlink(),"actual kernel control evidence is missing")
        kernel_control_evidence[artifact.name]={"path":artifact.relative_to(ROOT).as_posix(),"sha256":sha256(artifact)}
    print("NANODA NEGATIVE CONTROLS: ill-typed proof and unused forbidden axiom rejected", flush=True)
    return {"valid_export_accepted": True, "ill_typed_proof_rejected": True,
            "unused_forbidden_axiom_rejected": True,
            "different_valid_statement_passed_kernels_and_rejected_by_correspondence": True,
            "valid_weakened_source_passed_kernels_and_rejected_by_reviewed_contract": True,
            "source_contract_evidence": source_control_evidence,
            "kernel_control_evidence":kernel_control_evidence}


def source_contract_control() -> dict:
    """Compile two genuine source revisions; accept their proofs and reject weakening.

    The isolated module is never part of the project's reviewed baseline. Both
    exports are produced by Lean from source, rather than mutated NDJSON.
    """
    archived = {}
    with tempfile.TemporaryDirectory(prefix="source-contract-", dir=WORK) as directory:
        temporary = Path(directory)
        source = temporary / "ContractProbe.lean"
        environment = dict(ENV)
        environment["LEAN_PATH"] = str(temporary) + (
            ":" + environment["LEAN_PATH"] if environment.get("LEAN_PATH") else "")
        baseline = temporary / "reviewed.json"
        for label, statement, proof in [
                ("strong", "True ∧ True", "⟨True.intro, True.intro⟩"),
                ("weakened", "True", "True.intro")]:
            source.write_text("-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.\nmodule\n"
                              "@[expose] public section\n"
                              f"theorem ContractProbe.headline : {statement} := {proof}\n")
            result = process(["lake", "env", "lean", "-DwarningAsError=true",
                              "-DautoImplicit=false", "-o", str(source.with_suffix(".olean")),
                              str(source)], env=environment)
            require(result.returncode == 0, f"source-contract probe did not compile: {result.stderr}{result.stdout}")
            path = WORK / f"control-source-{label}.ndjson"
            inventory_path = WORK / f"control-source-{label}.inventory.json"
            with path.open("wb") as stream:
                result = process(["lake", "env", str(ROOT / ".lake/build/bin/stochastic_export"),
                                  str(inventory_path), "ContractProbe"], stdout=stream, env=environment)
            require(result.returncode == 0, f"source-contract probe export failed: {result.stderr}")
            inventory = json.loads(inventory_path.read_text())
            coverage(path, inventory)
            check_kernel(path, f"control-source-{label}")
            check_paranoid(path,f"control-source-{label}")
            if label == "strong":
                graph = ExportGraph(path)
                snapshot = graph.snapshot(["ContractProbe.headline"],
                                          {v["id"] for v in inventory["declarations"]})
                baseline.write_text(json.dumps({
                    "schema_version": 1,
                    "review": "Internal source-contract negative-control fixture; no external review",
                    "snapshot": snapshot}))
                verify_export(path, inventory, baseline)
            else:
                try:
                    verify_export(path, inventory, baseline)
                except RuntimeError as error:
                    require("source contract changed" in str(error),
                            f"weakened-source probe failed for another reason: {error}")
                    diagnostic = WORK/"control-source-weakened.contract.log"
                    diagnostic.write_text(str(error)+"\n")
                    archived[diagnostic.name] = {"path": diagnostic.relative_to(ROOT).as_posix(),
                                                "sha256": sha256(diagnostic)}
                else:
                    raise RuntimeError("reviewed contract accepted a weaker theorem in source")
            copies = {"lean": source, "ndjson": path, "inventory.json": inventory_path,
                      "olean": source.with_suffix(".olean"),
                      "olean.private": source.with_suffix(".olean.private"),
                      "olean.server": source.with_suffix(".olean.server")}
            for suffix in ["nanoda.json","nanoda.log","nanoda.receipt.json","paranoid.log","paranoid.receipt.json"]:
                copies[suffix]=WORK/f"control-source-{label}.{suffix}"
            if label == "strong":
                copies["reviewed.json"] = baseline
            for suffix, original in copies.items():
                destination = WORK/f"control-source-{label}.{suffix}"
                require(original.is_file() and not original.is_symlink() and not destination.is_symlink(),
                        "source-contract evidence is missing or symlinked")
                digest = sha256(original)
                if original!=destination: shutil.copyfile(original,destination)
                require(digest == sha256(destination), "source-contract evidence changed while archiving")
                archived[destination.name] = {"path": destination.relative_to(ROOT).as_posix(), "sha256": digest}
    print("SOURCE CONTRACT CONTROL: two valid source revisions checked; weakening rejected", flush=True)
    require(all(sha256(ROOT/entry["path"]) == entry["sha256"] for entry in archived.values()),
            "archived source-contract controls changed while checking")
    return archived


def certify(*, build: bool = True) -> dict:
    WORK.mkdir(parents=True, exist_ok=True)
    source_audit(project_sources(), quiet=not build)
    before = source_fingerprint()
    written = source_theorem_inventory()
    require(written["source_fingerprint"] == before, "source changed during theorem-command counting")
    if build:
        checked(["lake", "build"])
    prefix = toolchain_prefix()
    checker_pins = verify_current_toolchain(prefix)
    kernel, independent_pins = verify_nanoda_binary()
    kernel_hash = sha256(kernel)
    help_result = process([str(kernel), "--help"], quiet=True)
    require(help_result.returncode == 0 and bool(help_result.stdout), "nanoda did not identify itself")
    version = help_result.stdout.splitlines()[0].strip()
    require(version == NANODA_VERSION, f"unexpected nanoda version: {version}")
    modules = [module_name(source) for source in project_sources()]
    compiled_parts = compiled_module_fingerprint(modules)
    require("StochasticTools.Export" in modules, "exporter omitted from certification")
    groups = [("library-and-proof-tests", [name for name in modules if name not in {"Main", "RuntimeTests"}]),
              ("cli-entry", ["Main"]), ("runtime-tests", ["RuntimeTests"])]
    require(len(set(modules)) == len(modules), "duplicate project modules")
    result_groups = []
    for label, targets in groups:
        path, inventory = export(targets, label)
        result = coverage(path, inventory)
        reviewed_contracts = verify_export(path, inventory) if label == "library-and-proof-tests" else None
        correspondence = compare_source(path, targets, label)
        require(correspondence["owned_declarations"] == result["logical_declarations"]
                and correspondence["dependency_closure_declarations"] == result["dependency_closure_declarations"],
                "source/export coverage disagrees with the logical inventory")
        check_kernel(path, label)
        paranoid = prefix/"bin/leanchecker-paranoid"
        paranoid_hash = sha256(paranoid)
        replay = checked([str(paranoid), "--silent", "--from-export", str(path)], timeout=1200)
        diagnostic = WORK/f"{label}.paranoid.log"
        diagnostic.write_text(replay.stdout + replay.stderr)
        receipt = WORK/f"{label}.paranoid.receipt.json"
        receipt.write_text(json.dumps({"schema_version": 1, "checker": "leanchecker-paranoid",
            "exit_code": replay.returncode, "export_sha256": sha256(path),
            "binary_sha256": paranoid_hash, "diagnostic_sha256": sha256(diagnostic)},
            indent=2, sort_keys=True)+"\n")
        evidence_paths = {"nanoda_config": WORK/f"{label}.nanoda.json",
                          "nanoda_diagnostic": WORK/f"{label}.nanoda.log",
                          "nanoda_receipt": WORK/f"{label}.nanoda.receipt.json",
                          "paranoid_diagnostic": diagnostic, "paranoid_receipt": receipt}
        checker_evidence = {name: {"path": artifact.relative_to(ROOT).as_posix(), "sha256": sha256(artifact)}
                            for name, artifact in evidence_paths.items()}
        result_groups.append({"name": label, "modules": targets, **result,
                              "reviewed_contracts": reviewed_contracts,
                              "source_export_correspondence": correspondence,
                              "checker_evidence": checker_evidence,
                              "nanoda": "passed", "lean_kernel_from_export": "passed"})
    negative_controls = controls()
    require(all(sha256(ROOT/entry["path"]) == entry["sha256"]
                for group in result_groups for entry in group["checker_evidence"].values()),
            "archived kernel checking evidence changed while certifying")
    require(compiled_parts == compiled_module_fingerprint(modules), "module data changed during checking")
    require(kernel_hash == sha256(kernel) and independent_pins == verify_nanoda_binary()[1],
            "nanoda binary or source pins changed during checking")
    require(checker_pins == verify_current_toolchain(prefix), "checker binaries or pins changed during checking")
    require(before == source_fingerprint(), "sources changed while certification was running")
    record = {"schema_version": 1, "status": "passed",
              "generated_at": datetime.now(timezone.utc).isoformat(),
              "platform": {"system": platform.system(), "machine": platform.machine()},
              "source_fingerprint": before, "lean_version": "4.36.0", "lean_commit": LEAN_COMMIT,
              "independent_kernel": {"name": "nanoda", "version": version,
                                     "binary_sha256": kernel_hash, "official_checker_pins": checker_pins,
                                     "independent_checker_pins": independent_pins},
              "axiom_allowlist": sorted(ALLOWED_AXIOMS), "module_count": len(modules),
              "logical_declaration_count": sum(group["logical_declarations"] for group in result_groups),
              "written_library_theorems": {key: written[key] for key in
                  ("scope", "counting_unit", "source_authored_theorem_commands", "explicitly_private_commands")},
              "groups": result_groups, "negative_controls": negative_controls,
              "compiled_module_parts_sha256": compiled_parts}
    destination = ROOT / "docs/CERTIFICATION.json"
    temporary = destination.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    temporary.replace(destination)
    print(f"INDEPENDENTLY CERTIFIED: {len(modules)} modules, "
          f"{record['logical_declaration_count']} logical declarations; full private coverage", flush=True)
    return record


if __name__ == "__main__":
    try:
        certify()
    except (RuntimeError, OSError, ValueError) as error:
        print(f"CERTIFICATION FAILED: {error}", file=sys.stderr)
        sys.exit(1)
