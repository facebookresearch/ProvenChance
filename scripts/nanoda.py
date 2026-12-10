#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Verify bundled nanoda binaries or build a candidate from the locked source archive.

A candidate build does not create certification evidence or change artifact pins.
The release checker always verifies a pinned binary before executing it.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path, PurePosixPath
import platform
import shutil
import subprocess
import tarfile
import tempfile

from verification import ROOT, require, sha256

VERSION = "nanoda_bin 0.4.33"
COMMIT = "7aa17cf6d5aca6a298db935f5a317076db2d1e25"
SOURCE_SHA256 = "beaea6ee34af53036ac46e87fd8cb1d8040cce8520ff1a958a85e5b09d94391b"
LOCK_SHA256 = "b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2"
TARGETS = {"Darwin-arm64": "aarch64-apple-darwin", "Darwin-x86_64": "x86_64-apple-darwin",
           "Linux-aarch64": "aarch64-unknown-linux-gnu", "Linux-x86_64": "x86_64-unknown-linux-gnu"}


def package_resource(name: str) -> Path:
    relative = PurePosixPath(name)
    require(relative.parts[:2] == ("tools", "nanoda") and ".." not in relative.parts,
            "independent checker resources must be package artifacts")
    require(not any((ROOT.joinpath(*relative.parts[:length])).is_symlink()
                    for length in range(1, len(relative.parts)+1)),
            "independent checker resource has a symlink component")
    return ROOT / relative


def pins() -> dict:
    data = json.loads((ROOT / "scripts/nanoda-source.json").read_text())
    require(data.get("schema_version") == 1 and data.get("name") == "nanoda"
            and data.get("version") == VERSION and data.get("commit") == COMMIT,
            "invalid independent checker source pins")
    require(data["source"] == {"path": "tools/nanoda/source.tar.gz", "bytes": 97298,
                              "sha256": SOURCE_SHA256,
                              "url": f"https://codeload.github.com/ammkrn/nanoda_lib/tar.gz/{COMMIT}"}
            and data["cargo_lock_sha256"] == LOCK_SHA256 and data["rust_version"] == "1.95.0",
            "independent checker source or dependency pin was changed")
    source = package_resource(data["source"]["path"])
    require(source.is_file() and not source.is_symlink()
            and source.stat().st_size == data["source"]["bytes"]
            and sha256(source) == data["source"]["sha256"], "nanoda source archive differs from its pin")
    for name, artifact in data["resources"].items():
        path = package_resource(name)
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == artifact["bytes"]
                and sha256(path) == artifact["sha256"], "checker notice or build record differs from its pin")
    require({"tools/nanoda/RUST_NOTICES.txt", "tools/nanoda/THIRD_PARTY_LICENSES.txt"}
            <= data["resources"].keys(), "checker redistribution notices are missing")
    return data


def platform_key() -> str:
    machine = platform.machine()
    if platform.system() == "Linux" and machine == "arm64":
        machine = "aarch64"
    return f"{platform.system()}-{machine}"


def verify_binary() -> tuple[Path, dict]:
    data = pins()
    key = platform_key()
    require(key in data["platforms"], f"independent checker is not pinned for {key}")
    artifact = data["platforms"][key]
    require(key in TARGETS and artifact["target"] == TARGETS[key]
            and artifact["path"] == f"tools/nanoda/{key}/nanoda_bin"
            and artifact["build_record"] == f"tools/nanoda/{key}/build.json"
            and artifact["build_record"] in data["resources"],
            "checker platform or build-record identity differs from the package contract")
    binary = package_resource(artifact["path"])
    require(binary.is_file() and not binary.is_symlink()
            and binary.stat().st_size == artifact["bytes"] and sha256(binary) == artifact["sha256"],
            "independent checker binary differs from its pin")
    build = json.loads(package_resource(artifact["build_record"]).read_text())
    require(build["source_commit"] == COMMIT and build["source_archive_sha256"] == data["source"]["sha256"]
            and build["cargo_lock_sha256"] == data["cargo_lock_sha256"]
            and build["rustc"].startswith(f"rustc {data['rust_version']} ")
            and build["cargo"].startswith(f"cargo {data['rust_version']} ")
            and build["target"] == artifact["target"] and build["sha256"] == artifact["sha256"]
            and build["bytes"] == artifact["bytes"], "checker build provenance differs from its pins")
    require(build["command"] in (["cargo", "build", "--release", "--locked"],
                                 ["cargo", "build", "--release", "--locked", "--target", artifact["target"]]),
            "checker build was not locked to its dependency source")
    identified = subprocess.run([str(binary), "--help"], capture_output=True, text=True, timeout=30)
    require(identified.returncode == 0 and identified.stdout.splitlines()
            and identified.stdout.splitlines()[0].strip() == VERSION,
            "independent checker did not identify the pinned version")
    return binary, {"platform": key, "version": VERSION, "source_commit": COMMIT,
                    "source_archive": data["source"], "cargo_lock_sha256": data["cargo_lock_sha256"],
                    "binary": artifact}


def extract_source(destination: Path, data: dict) -> Path:
    expected_root = f"nanoda_lib-{COMMIT}"
    with tarfile.open(ROOT / data["source"]["path"], "r:gz") as archive:
        members = archive.getmembers()
        require(len(members) <= 1000, "unexpected checker source archive size")
        for member in members:
            path = PurePosixPath(member.name)
            require(path.parts and path.parts[0] == expected_root and not path.is_absolute()
                    and ".." not in path.parts and (member.isdir() or member.isfile()),
                    "unsafe or unexpected checker archive member")
            target = destination / path
            if member.isdir():
                target.mkdir(parents=True, exist_ok=True)
            else:
                require(member.size <= 10_000_000, "unexpected checker source file size")
                target.parent.mkdir(parents=True, exist_ok=True)
                stream = archive.extractfile(member)
                require(stream is not None, "missing checker source file")
                with stream, target.open("xb") as output:
                    shutil.copyfileobj(stream, output)
    source = destination / expected_root
    require(sha256(source / "Cargo.lock") == data["cargo_lock_sha256"], "checker dependency lock differs")
    return source


def build_candidate(output: Path, target: str | None) -> None:
    data = pins()
    require(not output.exists(), "refusing to overwrite a checker candidate")
    rust = subprocess.check_output(["rustc", "--version"], text=True).strip()
    cargo = subprocess.check_output(["cargo", "--version"], text=True).strip()
    require(rust.startswith(f"rustc {data['rust_version']} ")
            and cargo.startswith(f"cargo {data['rust_version']} "), "checker build needs pinned Rust and Cargo")
    work = ROOT / ".lake/checker-builds"
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="nanoda-", dir=work) as directory:
        source = extract_source(Path(directory), data)
        command = ["cargo", "build", "--release", "--locked"]
        if target:
            command += ["--target", target]
        subprocess.run(command, cwd=source, check=True)
        built = source / "target" / (target or "") / "release/nanoda_bin"
        require(built.is_file(), "checker build produced no binary")
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(built, output)
        output.chmod(0o755)
        record = {"source_commit": COMMIT, "source_archive_sha256": data["source"]["sha256"],
                  "cargo_lock_sha256": data["cargo_lock_sha256"], "rustc": rust, "cargo": cargo,
                  "target": target or subprocess.check_output(["rustc", "-vV"], text=True).split("host: ")[1].splitlines()[0],
                  "command": command, "bytes": output.stat().st_size, "sha256": sha256(output)}
        output.with_suffix(".build.json").write_text(json.dumps(record, indent=2, sort_keys=True)+"\n")
        print(json.dumps(record, sort_keys=True))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-candidate", type=Path)
    parser.add_argument("--target", choices=("aarch64-apple-darwin", "x86_64-apple-darwin",
                                            "aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"))
    args = parser.parse_args()
    if args.build_candidate is not None:
        build_candidate(args.build_candidate, args.target)
    else:
        require(args.target is None, "--target is only for a source build")
        _, record = verify_binary()
        print(json.dumps(record, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
