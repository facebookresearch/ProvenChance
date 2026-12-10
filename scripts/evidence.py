#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Stream deterministic proof evidence archives and validate checker receipts."""
from __future__ import annotations

from contextlib import contextmanager
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import tarfile
import tempfile

from verification import require, sha256

CHECKER_FILES = {'nanoda_config','nanoda_diagnostic','nanoda_receipt',
                 'paranoid_diagnostic','paranoid_receipt'}
NANODA_POLICY = {
    'permitted_axioms':['propext','Classical.choice','Quot.sound'],
    'unpermitted_axiom_hard_error':True,'unsafe_permit_all_axioms':False,
    'nat_extension':True,'string_extension':True,'num_threads':1,'print_success_message':False}


def unique_object(pairs):
    result={}
    for key,value in pairs:
        require(key not in result,'duplicate JSON evidence key')
        result[key]=value
    return result


def relative_name(value: str) -> PurePosixPath:
    require(isinstance(value,str) and value and '\\' not in value,
            'invalid evidence path')
    parts=value.split('/')
    require(all(part not in {'','.','..'} and re.fullmatch(r'[A-Za-z0-9_.-]+',part) for part in parts),
            'noncanonical evidence path')
    name=PurePosixPath(value)
    require(not name.is_absolute() and name.as_posix()==value,'evidence path escapes its root')
    return name


def digest_value(value: str) -> str:
    require(isinstance(value,str) and re.fullmatch(r'[0-9a-f]{64}',value) is not None,
            'invalid evidence digest')
    return value


@contextmanager
def open_artifact(root: Path, relative: str):
    """Open every component relative to an anchored directory descriptor."""
    name=relative_name(relative)
    descriptors=[]
    stream=None
    try:
        descriptor=os.open(root,os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW)
        descriptors.append(descriptor)
        for component in name.parts[:-1]:
            descriptor=os.open(component,os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW,dir_fd=descriptor)
            descriptors.append(descriptor)
        descriptor=os.open(name.parts[-1],os.O_RDONLY|os.O_NOFOLLOW,dir_fd=descriptor)
        descriptors.append(descriptor)
        require(stat.S_ISREG(os.fstat(descriptor).st_mode),'evidence artifact must be a regular file')
        stream=os.fdopen(descriptor,'rb')
        descriptors.pop()
        yield stream
    finally:
        if stream is not None: stream.close()
        for descriptor in reversed(descriptors): os.close(descriptor)


class HashingReader:
    def __init__(self,stream):
        self.stream=stream
        self.digest=hashlib.sha256()
        self.count=0

    def read(self,size: int=-1) -> bytes:
        require(size>=0,'unbounded evidence read is forbidden')
        data=self.stream.read(size)
        self.digest.update(data)
        self.count+=len(data)
        return data


class EvidenceBuilder:
    def __init__(self,root: Path):
        self.root=Path(root)
        self.files: dict[str,str]={}

    def hash(self,relative: str) -> str:
        digest=hashlib.sha256()
        with open_artifact(self.root,relative) as stream:
            for chunk in iter(lambda:stream.read(1024*1024),b''): digest.update(chunk)
        return digest.hexdigest()

    def add(self,relative: str,digest: str) -> None:
        relative_name(relative);digest_value(digest)
        require(relative!='EVIDENCE.json','reserved evidence manifest path')
        require(relative not in self.files or self.files[relative]==digest,'conflicting artifact digests')
        require(self.hash(relative)==digest,f'evidence changed: {relative}')
        self.files[relative]=digest

    def entry(self,value: dict) -> str:
        require(isinstance(value,dict) and set(value)=={'path','sha256'},'invalid evidence entry')
        self.add(value['path'],value['sha256'])
        return value['path']

    def read_json(self,relative: str) -> dict:
        require(relative in self.files,'JSON evidence must have a checked digest')
        with open_artifact(self.root,relative) as stream:
            require(os.fstat(stream.fileno()).st_size<=16*1024*1024,'oversized JSON evidence')
            value=json.load(stream,object_pairs_hook=unique_object)
        require(isinstance(value,dict),'evidence must be a JSON object')
        require(self.hash(relative)==self.files[relative],'JSON evidence changed during inspection')
        return value

    def checker_receipts(self,evidence: dict,export: str,export_digest: str,
                         nanoda_digest: str,paranoid_digest: str) -> None:
        require(set(evidence)==CHECKER_FILES,'both checker receipts and diagnostics are required')
        paths={name:self.entry(entry) for name,entry in evidence.items()}
        self.add(export,export_digest)
        configuration=self.read_json(paths['nanoda_config'])
        require(set(configuration)==set(NANODA_POLICY)|{'export_file_path'},'unrecognized nanoda policy')
        policy={name:configuration[name] for name in NANODA_POLICY}
        require(type(policy['num_threads']) is int and policy['num_threads']==1,
                'nanoda thread policy changed')
        require(isinstance(policy['permitted_axioms'],list)
                and len(policy['permitted_axioms'])==3
                and set(policy['permitted_axioms'])==set(NANODA_POLICY['permitted_axioms']),
                'nanoda axiom policy changed')
        require(all(type(policy[name]) is bool and policy[name] is NANODA_POLICY[name]
                    for name in NANODA_POLICY if name not in {'num_threads','permitted_axioms'}),
                'nanoda checking policy changed')
        require(isinstance(configuration['export_file_path'],str)
                and PurePosixPath(configuration['export_file_path']).name==PurePosixPath(export).name,
                'nanoda configuration belongs to another export')
        for name,checker,pin in [('nanoda','nanoda',nanoda_digest),
                                 ('paranoid','leanchecker-paranoid',paranoid_digest)]:
            receipt=self.read_json(paths[name+'_receipt'])
            require(type(receipt.get('schema_version')) is int and receipt['schema_version']==1
                    and receipt.get('checker')==checker
                    and type(receipt.get('exit_code')) is int and receipt['exit_code']==0,
                    'checker did not accept the evidence')
            require(receipt.get('export_sha256')==export_digest and receipt.get('binary_sha256')==pin
                    and receipt.get('diagnostic_sha256')==self.files[paths[name+'_diagnostic']],
                    'checker receipt has a different export, binary or diagnostic')
            if name=='nanoda':
                require(receipt.get('expected_success') is True
                        and receipt.get('config_sha256')==self.files[paths['nanoda_config']],
                        'nanoda receipt is a rejected control or uses another policy')

    def write(self,destination: Path,prefix: str,metadata: dict) -> dict:
        require(bool(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*',prefix)),'invalid evidence archive prefix')
        require(bool(self.files),'empty evidence bundle')
        destination=Path(destination)
        require(not destination.is_symlink(),'evidence archive must not be a symlink')
        destination.parent.mkdir(parents=True,exist_ok=True)
        manifest={'schema_version':1,'files_sha256':dict(sorted(self.files.items())),
                  'metadata':metadata}
        with tempfile.NamedTemporaryFile(prefix=destination.name+'.',suffix='.tmp',
                                         dir=destination.parent,delete=False) as temporary:
            temporary_path=Path(temporary.name)
        try:
            with temporary_path.open('wb') as raw,gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0) as compressed:
                with tarfile.open(fileobj=compressed,mode='w|') as archive:
                    for relative,digest in sorted(self.files.items()):
                        with open_artifact(self.root,relative) as stream:
                            size=os.fstat(stream.fileno()).st_size
                            information=tarfile.TarInfo(prefix+'/'+relative)
                            information.size=size;information.mode=0o644;information.mtime=0
                            information.uid=information.gid=0;information.uname=information.gname=''
                            reader=HashingReader(stream)
                            archive.addfile(information,reader)
                            require(reader.count==size and reader.digest.hexdigest()==digest,
                                    f'evidence changed while packaging: {relative}')
                    contents=(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode()
                    information=tarfile.TarInfo(prefix+'/EVIDENCE.json')
                    information.size=len(contents);information.mode=0o644;information.mtime=0
                    information.uid=information.gid=0;information.uname=information.gname=''
                    archive.addfile(information,io.BytesIO(contents))
            require(all(self.hash(name)==digest for name,digest in self.files.items()),
                    'evidence changed while packaging')
            temporary_path.replace(destination)
        finally:
            if temporary_path.exists(): temporary_path.unlink()
        return {'path':str(destination),'sha256':sha256(destination),
                'bytes':destination.stat().st_size,'artifacts':len(self.files)}
