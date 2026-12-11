#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Build a source snapshot, verify it in Ubuntu, and preserve bound evidence."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile

from verification import (ROOT, checked, distribution_sources, package_version, process, require,
                          sha256, source_fingerprint)

from platform_evidence import verify_platform_bundle

RECORDS = ("CERTIFICATION.json", "VALIDATION.json", "EXECUTION_WITNESSES.json", "BENCHMARKS.json")


def copy_snapshot_file(source: Path, destination: Path) -> None:
    """Preserve executable package resources and reject a changed copy."""
    require(source.is_file() and not source.is_symlink() and not destination.is_symlink(),
            "Docker source snapshot must contain regular files")
    digest = sha256(source)
    mode = stat.S_IMODE(source.stat().st_mode)
    shutil.copy2(source, destination)
    require(sha256(destination) == digest == sha256(source)
            and stat.S_IMODE(destination.stat().st_mode) == mode == stat.S_IMODE(source.stat().st_mode),
            "Docker snapshot file content or permissions changed")


def preserve_container_failure(command: list[str], container_id: str, logfile, current: dict, architecture: str):
    import hashlib
    import json
    from pathlib import Path
    import shutil
    import tarfile
    import tempfile
    from verification import ROOT, process, require, sha256
    base = ROOT / '.lake/docker-failures'
    require(not base.is_symlink(), 'Docker diagnostic directory is a symlink')
    base.mkdir(parents=True, exist_ok=True)
    folder = Path(tempfile.mkdtemp(prefix=architecture + '-' + current['sha256'][:12] + '-', dir=base))
    inspection = process(command + ['inspect', container_id, '--format', '{{json .State}}'], quiet=True)
    state = {'exit_code': inspection.returncode, 'stdout': inspection.stdout, 'stderr': inspection.stderr}
    (folder / 'CONTAINER_STATE.json').write_text(json.dumps(state, indent=2, sort_keys=True) + '\n')
    copies = {}
    for origin, target in [('/opt/provenchance/.lake/certification', 'certification'),
                           ('/opt/provenchance/docs/CERTIFICATION.json', 'CERTIFICATION.json')]:
        result = process(command + ['cp', container_id + ':' + origin, str(folder / target)],
                         quiet=True, timeout=300)
        copies[origin] = {'exit_code': result.returncode, 'stdout': result.stdout, 'stderr': result.stderr}
    (folder / 'COPY_RESULTS.json').write_text(json.dumps(copies, indent=2, sort_keys=True) + '\n')
    if logfile.is_file() and not logfile.is_symlink():
        shutil.copyfile(logfile, folder / 'verification.log')
    files = sorted(path for path in folder.rglob('*') if path.is_file())
    require(all(not path.is_symlink() for path in files), 'Container diagnostics contain a file symlink')
    hashes = {path.relative_to(folder).as_posix(): {'bytes': path.stat().st_size, 'sha256': sha256(path)}
              for path in files}
    archive = folder / 'diagnostics.tar.gz'
    with tarfile.open(archive, 'w:gz', compresslevel=1) as stream:
        for path in files:
            stream.add(path, arcname=path.relative_to(folder).as_posix(), recursive=False)
    with tarfile.open(archive, 'r:gz') as stream:
        members = stream.getmembers()
        require(len(members) == len(hashes) and {member.name for member in members} == set(hashes),
                'Container diagnostic archive coverage differs')
        for member in members:
            require(member.isfile() and member.size == hashes[member.name]['bytes'],
                    'Container diagnostic archive entry differs')
            content = stream.extractfile(member)
            require(content is not None and hashlib.file_digest(content, 'sha256').hexdigest() == hashes[member.name]['sha256'],
                    'Container diagnostic archive bytes differ')
    require(all(sha256(folder / name) == record['sha256'] for name, record in hashes.items()),
            'Container diagnostic files changed while being preserved')
    record = {'status': 'failed-container-diagnostics-preserved', 'source_fingerprint': current,
        'container_id': container_id, 'platform': 'linux/' + architecture,
        'archive': archive.relative_to(ROOT).as_posix(), 'archive_sha256': sha256(archive),
        'files': hashes, 'copy_results': copies,
        'scope': 'Exact storage of available diagnostics from an actual failed container. This is not a passed mathematical, execution, or release certificate.'}
    (folder / 'PRESERVATION.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
    copied = folder / 'certification'
    if copied.is_dir() and not copied.is_symlink():
        shutil.rmtree(copied)
    return folder


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--context", help="Docker context; defaults to the active context")
    parser.add_argument("--platform", choices=("linux/arm64", "linux/amd64"),
                        help="Linux architecture; defaults to the Docker engine's architecture")
    parser.add_argument("--cpus", type=int, default=4)
    parser.add_argument("--memory", default="12g")
    parser.add_argument("--build-arg", action="append", default=[],
                        choices=("http_proxy", "https_proxy", "no_proxy", "HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY"),
                        help="forward a standard proxy build argument from the environment")
    args = parser.parse_args()
    require(args.cpus >= 1 and re.fullmatch(r"[1-9][0-9]*[gm]", args.memory) is not None,
            "positive CPU count and memory size required")
    command = ["docker"] + (["--context", args.context] if args.context else [])
    if args.platform is None:
        information = process(command + ["info", "--format", "{{.Architecture}}"], quiet=True)
        require(information.returncode == 0, f"Docker engine unavailable: {information.stderr[-2000:]}")
        architecture = {"aarch64": "arm64", "arm64": "arm64", "x86_64": "amd64", "amd64": "amd64"}.get(
            information.stdout.strip())
        require(architecture is not None, "Docker engine must support arm64 or amd64")
        args.platform = f"linux/{architecture}"
    current = source_fingerprint()
    version = package_version()
    architecture = args.platform.split("/")[1]
    tag = f"provenchance:verify-{version}-{architecture}-{str(current['sha256'])[:12]}"
    work = ROOT / ".lake"
    work.mkdir(exist_ok=True)
    log = work / f"docker-{architecture}.log"
    container_id = None
    with tempfile.TemporaryDirectory(prefix="docker-snapshot-", dir=work) as directory:
        snapshot = Path(directory) / "source"
        snapshot.mkdir()
        for source in distribution_sources():
            relative = source.relative_to(ROOT).as_posix()
            if relative in current["files"]:
                require(sha256(source) == current["files"][relative],
                        f"source changed before Docker snapshot: {relative}")
            destination = snapshot / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            copy_snapshot_file(source, destination)
        require(source_fingerprint() == current, "source changed while taking the Docker snapshot")
        with log.open("wb") as output:
            checked(command + ["build", "--platform", args.platform, "--tag", tag,
                               "--build-arg", f"SOURCE_FINGERPRINT={current['sha256']}",
                               *[entry for name in args.build_arg for entry in ("--build-arg", name)],
                               "--progress", "plain", str(snapshot)], timeout=7200, stdout=output,
                    stderr=subprocess.STDOUT)
            inspection = process(command + ["image", "inspect", tag, "--format", "{{json .}}"], quiet=True)
            require(inspection.returncode == 0, "cannot inspect the built Docker image")
            image = json.loads(inspection.stdout)
            require(image["Os"] == "linux" and image["Architecture"] == architecture,
                    "Docker image architecture does not match the requested platform")
            require(image["Config"]["Labels"]["org.provenchance.source-fingerprint"] == current["sha256"],
                    "Docker image does not bind the source snapshot")
            created = checked(command + ["create", "--network", "none", "--cpus", str(args.cpus),
                                         "--memory", args.memory, tag, "verify"]).stdout.strip()
            require(re.fullmatch(r"[0-9a-f]{64}", created) is not None, "invalid Docker container identifier")
            container_id = created
            try:
                checked(command + ["start", "--attach", container_id], timeout=18000, stdout=output,
                        stderr=subprocess.STDOUT)
                inspection = process(command + ["inspect", container_id,
                                                 "--format", "{{json .State}}"], quiet=True)
                require(inspection.returncode == 0, "cannot inspect the verification container")
                state = json.loads(inspection.stdout)
                require(state["Status"] == "exited" and state["ExitCode"] == 0 and not state["OOMKilled"],
                        "container gate failed, remained running, or exhausted memory")
                evidence = Path(directory) / "evidence"
                evidence.mkdir()
                checked(command + ["cp", f"{container_id}:/evidence/.", str(evidence)])
                observed = json.loads((evidence / "CONTAINER.json").read_text())
                require(observed.get("schema_version") == 1 and observed.get("status") == "passed"
                        and observed.get("source_fingerprint") == current
                        and observed.get("system") == "Linux" and observed.get("full_verification") is True
                        and observed.get("benchmarks") is True,
                        "Ubuntu container record is incomplete or belongs to another snapshot")
                record_hashes = observed["records_sha256"]
                require(set(record_hashes) == set(RECORDS), "container omitted verification evidence")
                summary_records = {}
                for name in RECORDS:
                    record = json.loads((evidence / name).read_text())
                    summary_records[name] = record
                    require(sha256(evidence / name) == record_hashes[name]
                            and record.get("source_fingerprint") == current and record.get("status") == "passed",
                            f"container record hash or source binding failed: {name}")
                bundle = observed.get("full_artifact_evidence")
                verify_platform_bundle(evidence,bundle,current,summary_records)
                require(source_fingerprint() == current,
                        "host source changed during Docker verification; no current-platform claim is recorded")
                relative = Path("docs/platforms") / f"ubuntu-24.04-{architecture}"
                destination = ROOT / relative
                destination.mkdir(parents=True, exist_ok=True)
                for name in (*RECORDS, "CONTAINER.json"):
                    shutil.copyfile(evidence / name, destination / name)
                bundle_source = evidence / bundle["file_name"]
                bundle_destination = destination / bundle["file_name"]
                shutil.copyfile(bundle_source,bundle_destination)
                require(sha256(bundle_source)==bundle["sha256"] and sha256(bundle_destination)==bundle["sha256"],
                        "complete Ubuntu artifact archive changed while copying")
                summary = {"schema_version": 1, "status": "passed",
                           "completed_utc": datetime.now(timezone.utc).isoformat(),
                           "source_fingerprint": current, "image": tag, "image_id": image["Id"],
                           "platform": args.platform, "network_during_verification": "none",
                           "evidence_directory": relative.as_posix(),
                           "full_artifact_evidence": {**bundle,"path":(relative/bundle["file_name"]).as_posix()},
                           "records_sha256": {name: sha256(destination / name)
                                               for name in (*RECORDS, "CONTAINER.json")}}
                target = ROOT / "docs/CONTAINER_VALIDATION.json"
                temporary = target.with_suffix(".json.tmp")
                temporary.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
                temporary.replace(target)
            except Exception:
                output.flush()
                try:
                    diagnostics = preserve_container_failure(command, container_id, log, current, architecture)
                    print(f"DOCKER FAILURE DIAGNOSTICS: {diagnostics.relative_to(ROOT)}", file=sys.stderr)
                except Exception as capture_error:
                    print(f"DOCKER FAILURE DIAGNOSTICS UNAVAILABLE: {capture_error}", file=sys.stderr)
                raise
            finally:
                process(command + ["rm", "--force", container_id], quiet=True)
    print(f"DOCKER PASS: {tag}; {args.platform}; full gate and benchmarks; {log.relative_to(ROOT)}")


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(f"DOCKER VERIFICATION FAILED: {error}", file=sys.stderr)
        sys.exit(1)
