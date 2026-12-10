#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Install a pinned Linux Lean archive, including its independent checkers."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main() -> None:
    if len(sys.argv) != 3:
        raise RuntimeError("usage: install_toolchain.py TARGETARCH PREFIX")
    architecture, destination = sys.argv[1:]
    lock = json.loads(Path(__file__).with_name("toolchains.json").read_text())
    if architecture not in lock["archives"]:
        raise RuntimeError(f"unsupported Linux architecture: {architecture}")
    artifact = lock["archives"][architecture]
    prefix = Path(destination)
    if prefix.exists():
        raise RuntimeError(f"refusing to overwrite an existing toolchain: {prefix}")
    with tempfile.TemporaryDirectory(prefix="provenchance-toolchain-") as directory:
        archive = Path(directory) / "lean.tar.zst"
        subprocess.run(["curl", "--fail", "--location", "--silent", "--show-error",
                        "--retry", "3", "--output", str(archive), artifact["url"]], check=True)
        digest = hashlib.sha256()
        with archive.open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(block)
        if archive.stat().st_size != artifact["bytes"] or digest.hexdigest() != artifact["sha256"]:
            raise RuntimeError("Lean download does not match the pinned size and SHA-256")
        prefix.mkdir(parents=True)
        subprocess.run(["tar", "--zstd", "-xf", str(archive), "--strip-components=1",
                        "-C", str(prefix)], check=True)
    commit = subprocess.check_output([str(prefix / "bin/lean"), "--githash"], text=True).strip()
    if commit != lock["lean_commit"]:
        raise RuntimeError("downloaded Lean has an unexpected source commit")
    help_text = subprocess.check_output([str(prefix / "bin/nanoda_bin"), "--help"], text=True)
    version = help_text.splitlines()[0].strip()
    if version != lock["nanoda_version"]:
        raise RuntimeError("downloaded independent checker has an unexpected version")
    for name in ("lake", "leanchecker-paranoid", "leanexport"):
        if not (prefix / "bin" / name).is_file():
            raise RuntimeError(f"pinned toolchain is missing {name}")
    print(f"Installed Lean {lock['lean_version']} ({commit}), {version}, linux/{architecture}")


if __name__ == "__main__":
    main()
