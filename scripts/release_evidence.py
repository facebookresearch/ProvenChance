#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Package the complete local and Ubuntu evidence as separate release assets."""
from __future__ import annotations

import hashlib
from pathlib import Path
import platform
import tempfile

from evidence import EvidenceBuilder, open_artifact, relative_name
from evidence_collect import EvidenceCollector
from evidence_replay import inspect_archive
from platform_evidence import RECORDS, verify_platform_bundle
from verification import ROOT, package_version, require, sha256, source_fingerprint


def ubuntu_bundle(container: dict, current: dict) -> tuple[Path, dict]:
    require(type(container.get('schema_version')) is int and container['schema_version']==1
            and container.get('status')=='passed' and container.get('source_fingerprint')==current
            and container.get('network_during_verification')=='none',
            'complete offline Ubuntu evidence is stale or missing')
    architecture=container.get('platform')
    require(architecture in {'linux/arm64','linux/amd64'},'unsupported Ubuntu evidence architecture')
    expected_machine={'linux/arm64':'aarch64','linux/amd64':'x86_64'}[architecture]
    directory='docs/platforms/ubuntu-24.04-'+architecture.split('/')[1]
    require(container.get('evidence_directory')==directory,'Ubuntu evidence directory differs from its platform')
    full=container.get('full_artifact_evidence')
    require(isinstance(full,dict) and set(full)=={'path','file_name','sha256','bytes','artifacts','logical_exports'},
            'complete Ubuntu export and native artifact archive is required')
    name=relative_name(full['file_name'])
    require(len(name.parts)==1 and full['path']==directory+'/'+full['file_name'],
            'Ubuntu artifact path escapes its evidence directory')
    builder=EvidenceBuilder(ROOT)
    hashes=container.get('records_sha256',{})
    require(isinstance(hashes,dict) and set(hashes)=={*RECORDS,'CONTAINER.json'},
            'Ubuntu summary evidence is incomplete')
    records={}
    for name,digest in hashes.items():
        relative=directory+'/'+name
        builder.add(relative,digest)
        record=builder.read_json(relative)
        require(record.get('status')=='passed' and record.get('source_fingerprint')==current,
                'Ubuntu summary belongs to another source snapshot')
        if name in RECORDS: records[name]=record
        else:
            require(record.get('system')=='Linux' and record.get('machine')==expected_machine
                    and record.get('full_verification') is True and record.get('benchmarks') is True
                    and record.get('records_sha256')=={key:value for key,value in hashes.items() if key in RECORDS}
                    and record.get('full_artifact_evidence')=={key:value for key,value in full.items() if key!='path'},
                    'Ubuntu container receipt belongs to another artifact archive')
    entry={key:value for key,value in full.items() if key!='path'}
    manifest=verify_platform_bundle(ROOT/directory,entry,current,records)
    require(manifest['metadata']['machine']==expected_machine,
            'Ubuntu artifact archive belongs to another architecture')
    return ROOT/full['path'],entry


def copy_archive(source: Path,destination: Path,entry: dict) -> dict:
    """Copy with bounded memory and retain the previous asset on mismatch."""
    relative=Path(source).relative_to(ROOT).as_posix()
    require(not destination.is_symlink(),'release evidence destination is a symlink')
    destination.parent.mkdir(parents=True,exist_ok=True)
    require(not destination.parent.is_symlink(),'release evidence directory is a symlink')
    with tempfile.NamedTemporaryFile(prefix=destination.name+'.',suffix='.tmp',
                                     dir=destination.parent,delete=False) as temporary:
        temporary_path=Path(temporary.name)
    try:
        digest=hashlib.sha256();count=0
        with open_artifact(ROOT,relative) as source_stream,temporary_path.open('wb') as output:
            for chunk in iter(lambda:source_stream.read(1024*1024),b''):
                output.write(chunk);digest.update(chunk);count+=len(chunk)
        require(count==entry['bytes'] and digest.hexdigest()==entry['sha256'],
                'Ubuntu evidence changed during release copying')
        require(EvidenceBuilder(ROOT).hash(relative)==entry['sha256'],
                'Ubuntu evidence changed before release copying completed')
        temporary_path.replace(destination)
    finally:
        if temporary_path.exists():temporary_path.unlink()
    return {**entry,'file_name':destination.name}


def write_native_bundle(destination: Path,current: dict) -> dict:
    require(source_fingerprint()==current,'source changed before native evidence collection')
    collector=EvidenceCollector(ROOT)
    metadata=collector.collect_local()
    require(platform.system()=='Darwin','separate native macOS evidence is required')
    validation=collector.builder.read_json('docs/VALIDATION.json')
    native=validation.get('platform',{})
    require(native.get('system')=='Darwin' and native.get('machine')==platform.machine(),
            'native macOS evidence belongs to another host architecture')
    metadata.update({'system':'Darwin','machine':platform.machine()})
    prefix=f'provenchance-{package_version()}-macos-{platform.machine()}-{current["sha256"][:12]}-evidence'
    local=collector.builder.write(destination/(prefix+'.tar.gz'),prefix,metadata)
    _,manifest=inspect_archive(Path(local['path']),local['sha256'])
    require(manifest['metadata']==metadata and manifest['files_sha256']==collector.builder.files,
            'local release evidence differs from its collected artifacts')
    local_entry={'file_name':Path(local['path']).name,'sha256':local['sha256'],'bytes':local['bytes'],
                 'artifacts':local['artifacts'],'logical_exports':len(collector.specifications),
                 'platform':'macos/'+platform.machine()}
    require(source_fingerprint()==current,'source changed during native evidence packaging')
    return local_entry


def write_release_evidence(destination: Path,current: dict,container: dict) -> list[dict]:
    require(source_fingerprint()==current,'source changed before release evidence collection')
    source,entry=ubuntu_bundle(container,current)
    local_entry=write_native_bundle(destination,current)
    linux_entry={**copy_archive(source,destination/entry['file_name'],entry),'platform':container['platform']}
    require(source_fingerprint()==current,'source changed during release evidence packaging')
    return [local_entry,linux_entry]
