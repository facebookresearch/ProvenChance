#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Run the installed CLI or the complete offline Ubuntu verification gate."""

from __future__ import annotations

from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from verification import checked, require, sha256, source_fingerprint
from platform_evidence import write_platform_bundle

RECORDS = ("CERTIFICATION.json", "VALIDATION.json", "EXECUTION_WITNESSES.json", "BENCHMARKS.json")


def main() -> None:
    arguments = sys.argv[1:] or ["verify"]
    if arguments[0] != "verify":
        executable = ROOT / ".lake/build/bin/provenchance"
        os.execv(str(executable), [str(executable), *arguments])
    require(arguments == ["verify"], "verify takes no extra arguments")
    require(platform.system() == "Linux", "this gate must execute in Linux")
    distro = dict(line.split("=", 1) for line in Path("/etc/os-release").read_text().splitlines()
                  if "=" in line)
    distro = {name: value.strip('"') for name, value in distro.items()}
    require(distro.get("ID") == "ubuntu" and distro.get("VERSION_ID") == "24.04",
            "verification requires Ubuntu 24.04")
    before = source_fingerprint()
    checked([sys.executable, "scripts/check.py"], timeout=14400, stdout=sys.stdout.buffer)
    checked([sys.executable, "scripts/bench.py"], timeout=3600, stdout=sys.stdout.buffer)
    require(source_fingerprint() == before, "source changed during container verification")
    destination = Path("/evidence")
    destination.mkdir(exist_ok=True)
    hashes = {}
    for name in RECORDS:
        source = ROOT / "docs" / name
        record = json.loads(source.read_text())
        require(record.get("status") == "passed" and record.get("source_fingerprint") == before,
                f"container evidence is incomplete or stale: {name}")
        shutil.copyfile(source, destination / name)
        hashes[name] = sha256(source)
    bundle=write_platform_bundle(destination,{"system":platform.system(),"machine":platform.machine(),
                                             "distribution":distro},before)
    record = {"schema_version": 1, "status": "passed",
              "completed_utc": datetime.now(timezone.utc).isoformat(),
              "source_fingerprint": before, "system": platform.system(),
              "machine": platform.machine(), "platform": platform.platform(),
              "distribution": distro, "records_sha256": hashes,
              "full_verification": True, "benchmarks": True, "full_artifact_evidence": bundle}
    (destination / "CONTAINER.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(f"UBUNTU CONTAINER PASS: {platform.machine()}; source {before['sha256']}", flush=True)


if __name__ == "__main__":
    main()
