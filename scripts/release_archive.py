#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Stream a deterministic, hash-bound source archive with its release manifest."""
from __future__ import annotations

import gzip
import io
import json
import os
from pathlib import Path
import re
import tarfile
import tempfile

from evidence import EvidenceBuilder,HashingReader,open_artifact,relative_name,digest_value
from verification import require,sha256


def write_source_archive(root: Path,destination: Path,prefix: str,hashes: dict,manifest: dict) -> dict:
    require(isinstance(prefix,str) and re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*',prefix) is not None,
            'invalid source archive prefix')
    require(bool(hashes) and manifest.get('files_sha256')==hashes,'source manifest differs from the requested files')
    for name,digest in hashes.items():
        relative_name(name);digest_value(digest)
        require(name!='RELEASE.json','release manifest path is reserved')
    destination=Path(destination)
    require(not destination.is_symlink(),'source archive destination is a symlink')
    destination.parent.mkdir(parents=True,exist_ok=True)
    require(not destination.parent.is_symlink(),'source archive directory is a symlink')
    manifest_bytes=(json.dumps(manifest,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with tempfile.NamedTemporaryFile(prefix=destination.name+'.',suffix='.tmp',
                                     dir=destination.parent,delete=False) as temporary:
        temporary_path=Path(temporary.name)
    try:
        with temporary_path.open('wb') as raw,gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0) as compressed:
            with tarfile.open(fileobj=compressed,mode='w|') as archive:
                for name,digest in sorted(hashes.items()):
                    with open_artifact(root,name) as stream:
                        size=os.fstat(stream.fileno()).st_size
                        member=tarfile.TarInfo(prefix+'/'+name)
                        member.size=size;member.mtime=0;member.uid=member.gid=0
                        member.uname=member.gname=''
                        member.mode=0o755 if name.startswith('tools/nanoda/') and name.endswith('/nanoda_bin') else 0o644
                        reader=HashingReader(stream);archive.addfile(member,reader)
                        require(reader.count==size and reader.digest.hexdigest()==digest,
                                f'source changed during archive creation: {name}')
                member=tarfile.TarInfo(prefix+'/RELEASE.json')
                member.size=len(manifest_bytes);member.mode=0o644;member.mtime=0
                member.uid=member.gid=0;member.uname=member.gname=''
                archive.addfile(member,io.BytesIO(manifest_bytes))
        builder=EvidenceBuilder(root)
        require(all(builder.hash(name)==digest for name,digest in hashes.items()),
                'source changed while packaging')
        temporary_path.replace(destination)
    finally:
        if temporary_path.exists():temporary_path.unlink()
    return {'file_name':destination.name,'sha256':sha256(destination),'bytes':destination.stat().st_size,
            'source_files':len(hashes)}
