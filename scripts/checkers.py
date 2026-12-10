#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Require the checker binaries extracted from four hash-verified Lean archives."""

from pathlib import Path
import json
import platform

from verification import ROOT, require, sha256


def verify_checker_files(prefix: Path, lock: dict, platform_key: str) -> dict:
    require(lock.get("schema_version") == 1 and lock.get("lean_version") == "4.36.0"
            and lock.get("lean_commit") == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
            and lock.get("nanoda_version") == "nanoda_bin 0.4.17", "invalid checker pin policy")
    require(platform_key in lock["platforms"], f"checker binaries are not pinned for {platform_key}")
    expected = lock["platforms"][platform_key]
    require(set(expected["binaries"]) == {"nanoda_bin", "leanchecker-paranoid"},
            "both independent checking paths must be pinned")
    for name, pin in expected["binaries"].items():
        path = prefix / "bin" / name
        require(path.is_file() and path.stat().st_size == pin["bytes"]
                and sha256(path) == pin["sha256"], f"checker binary does not match the official pin: {name}")
    return {"platform": platform_key, "official_archive": expected["archive"],
            "binaries": expected["binaries"]}


def verify_current_toolchain(prefix: Path) -> dict:
    machine = platform.machine()
    if platform.system() == "Linux" and machine == "arm64":
        machine = "aarch64"
    key = f"{platform.system()}-{machine}"
    lock = json.loads((ROOT / "scripts/checkers.json").read_text())
    return verify_checker_files(prefix, lock, key)
