#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Certify every added or changed Lean module from the December 14 review."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import gzip
import json
from pathlib import Path
import platform
import shutil
import sys
import time

import certify
from verification import (ROOT, checked, compiled_module_fingerprint, project_sources,
                          native_executable_fingerprint, require, sha256, source_audit, source_fingerprint)


def groups() -> dict[str, list[str]]:
    document = json.loads((ROOT / "scripts/research-modules.json").read_text())
    require(document.get("schema_version") == 1 and
            document.get("review") == "NA",
            "unknown research module inventory")
    result = document["groups"]
    require(set(result) == {"sources", "numeric", "cftp", "inference", "privacy", "runtime"},
            "research inventory omitted a required group")
    modules = [module for values in result.values() for module in values]
    require(len(modules) == 102 and len(set(modules)) == 102, "research module coverage differs")
    require(all((ROOT / Path(*module.split(".")).with_suffix(".lean")).is_file()
                for module in modules), "research inventory contains a missing module")
    return result


def compress_export(path: Path) -> dict:
    """Keep independently checked bytes in a verified lossless representation."""
    digest, size = sha256(path), path.stat().st_size
    compressed = path.with_suffix(path.suffix + ".gz")
    require(not compressed.exists(), "refusing to overwrite a compressed proof export")
    with path.open("rb") as source, gzip.open(compressed, "wb", compresslevel=6) as target:
        shutil.copyfileobj(source, target, length=1024 * 1024)
    import hashlib
    check = hashlib.sha256()
    observed = 0
    with gzip.open(compressed, "rb") as source:
        while block := source.read(1024 * 1024):
            check.update(block)
            observed += len(block)
    require(check.hexdigest() == digest and observed == size and sha256(path) == digest,
            "compressed proof export changed bytes")
    record = {"file": compressed.name, "sha256": sha256(compressed),
              "uncompressed_sha256": digest, "uncompressed_bytes": size,
              "compressed_bytes": compressed.stat().st_size}
    path.unlink()
    return record


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", action="append", choices=tuple(groups()),
                        help="check selected groups; defaults to all six")
    args = parser.parse_args()
    selected = list(dict.fromkeys(args.group or groups()))
    inventory = groups()
    fingerprint = source_fingerprint()
    source_audit(project_sources())
    modules = [module for label in selected for module in inventory[label]]
    checked(["lake", "build", *["+" + module + ":olean" for module in modules], "stochastic_export"],
            timeout=7200, stdout=sys.stdout.buffer)
    require(source_fingerprint() == fingerprint, "sources changed during research compilation")
    destination = ROOT / ".lake/research-certification" / str(fingerprint["sha256"])[:16]
    destination.mkdir(parents=True, exist_ok=True)
    certify.WORK = destination
    exporter = native_executable_fingerprint()["stochastic_export"]
    exporter_modules = compiled_module_fingerprint(["StochasticTools.Export", "StochasticTools.Correspondence"])
    records = {}
    for label in selected:
        require(not (destination / (label + ".certificate.json")).exists(),
                "a certificate for this immutable snapshot already exists")
        started = time.monotonic()
        owned = inventory[label]
        source_hashes = {module: sha256(ROOT / Path(*module.split(".")).with_suffix(".lean"))
                         for module in owned}
        compiled = compiled_module_fingerprint(owned)
        print(f"RESEARCH CERTIFICATION: {label}; {len(owned)} modules", flush=True)
        exported, declarations = certify.export(owned, label)
        coverage = certify.coverage(exported, declarations)
        certify.check_kernel(exported, label)
        certify.check_paranoid(exported, label)
        correspondence = certify.compare_source(exported, owned, label)
        require(compiled_module_fingerprint(owned) == compiled and source_fingerprint() == fingerprint,
                "source or compiled declarations changed during independent checking")
        require(native_executable_fingerprint()["stochastic_export"] == exporter
                and compiled_module_fingerprint(["StochasticTools.Export", "StochasticTools.Correspondence"]) == exporter_modules,
                "exporter changed during independent checking")
        checker_paths = {
            "nanoda_config": destination / (label + ".nanoda.json"),
            "nanoda_diagnostic": destination / (label + ".nanoda.log"),
            "nanoda_receipt": destination / (label + ".nanoda.receipt.json"),
            "paranoid_diagnostic": destination / (label + ".paranoid.log"),
            "paranoid_receipt": destination / (label + ".paranoid.receipt.json"),
            "correspondence_report": destination / (label + ".correspondence.json"),
            "correspondence_diagnostic": destination / (label + ".correspondence.log"),
        }
        checker_evidence = {name: {"path": path.relative_to(ROOT).as_posix(), "sha256": sha256(path)}
                            for name, path in checker_paths.items()}
        compressed = compress_export(exported)
        require(compressed["uncompressed_sha256"] == coverage["export_sha256"],
                "archived export differs from the independently checked proof")
        record = {"schema_version": 1, "status": "passed", "modules": owned,
                  "source_fingerprint": fingerprint, "source_sha256": source_hashes,
                  "compiled_modules": compiled, "coverage": coverage,
                  "exporter_executable_sha256": exporter, "exporter_compiled_modules": exporter_modules,
                  "checker_evidence": checker_evidence,
                  "source_export_correspondence": correspondence, "export": compressed,
                  "elapsed_seconds": time.monotonic() - started,
                  "scope": "Every logical declaration in the listed modules and its complete dependency closure; not a full release gate."}
        target = destination / (label + ".certificate.json")
        target.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        records[label] = {"certificate": {"file": target.name, "sha256": sha256(target)},
                          "export": compressed}
    manifest = {"schema_version": 1, "status": "passed", "source_fingerprint": fingerprint,
                "completed_utc": datetime.now(timezone.utc).isoformat(),
                "platform": {"system": platform.system(), "machine": platform.machine()},
                "selected_groups": selected, "all_research_groups": set(selected) == set(inventory),
                "groups": records,
                "scope": "Incremental mathematical certification; native behavior and complete release certification are separate checks."}
    target = destination / ("MANIFEST-" + "-".join(selected) + ".json")
    require(not target.exists(), "refusing to overwrite an existing certification manifest")
    target.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    print(f"RESEARCH CERTIFICATION PASS: {target.relative_to(ROOT)}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError) as error:
        print(f"RESEARCH CERTIFICATION FAILED: {error}", file=sys.stderr)
        sys.exit(1)
