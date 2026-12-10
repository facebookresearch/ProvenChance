#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Verify evidence archives and replay self-contained logical exports offline.

The published archive digest identifies the requested snapshot. Both pinned
kernels recheck its complete exports, including private ownership roots. The
archived source comparison is checked for integrity, but fresh compilation or
source-graph reconstruction additionally needs the pinned dependency checkout.
"""
from __future__ import annotations

import hashlib
import gzip
import json
import os
from pathlib import Path, PurePosixPath
import tarfile
import tempfile

from evidence import EvidenceBuilder, NANODA_POLICY, digest_value, relative_name
from verification import require, sha256, process
from certify import coverage, toolchain_prefix
from nanoda import verify_binary as verify_nanoda_binary, pins as nanoda_pins
from checkers import verify_current_toolchain
from verification import ROOT

MAX_JSON_BYTES=16*1024*1024
MAX_MEMBER_BYTES=2*1024**3
MAX_ARCHIVE_BYTES=64*1024**3
MAX_MEMBERS=100000


def unique_object(pairs):
    result={}
    for key,value in pairs:
        require(key not in result,'duplicate JSON evidence key')
        result[key]=value
    return result


def checked_json(data: bytes) -> dict:
    require(len(data)<=MAX_JSON_BYTES,'oversized JSON evidence')
    value=json.loads(data,object_pairs_hook=unique_object)
    require(isinstance(value,dict),'JSON evidence must be an object')
    return value


def finish_archive(archive) -> None:
    """Consume canonical zero padding and force gzip CRC/footer validation."""
    count=0
    while chunk:=archive.fileobj.read(4096):
        count+=len(chunk)
        require(count<=10240 and not chunk.strip(b'\0'),'unexpected data after the evidence archive')
    require(count>=512,'missing second tar end marker')


def inspect_archive(path: Path, expected_sha256: str) -> tuple[str,dict]:
    digest_value(expected_sha256)
    require(path.is_file() and not path.is_symlink() and sha256(path)==expected_sha256,
            'evidence archive differs from the requested digest')
    seen={};prefix=None;manifest=None;total=0
    with path.open('rb') as raw,gzip.GzipFile(fileobj=raw,mode='rb') as decoded, \
            tarfile.open(fileobj=decoded,mode='r|') as archive:
        for member in archive:
            name=relative_name(member.name)
            require(len(name.parts)>=2 and member.isfile() and not member.issparse(),
                    'evidence archive contains a link, directory or special member')
            require(prefix is None or name.parts[0]==prefix,'multiple evidence archive roots')
            prefix=name.parts[0]
            relative=PurePosixPath(*name.parts[1:]).as_posix()
            require(relative not in seen and len(seen)<MAX_MEMBERS,'duplicate or excessive archive members')
            require(0<=member.size<=MAX_MEMBER_BYTES,'oversized evidence archive member')
            total+=member.size
            require(total<=MAX_ARCHIVE_BYTES,'oversized evidence archive')
            stream=archive.extractfile(member);require(stream is not None,'missing evidence member bytes')
            if relative=='EVIDENCE.json':
                require(member.size<=MAX_JSON_BYTES,'oversized evidence manifest')
                with stream: manifest=checked_json(stream.read(member.size))
                seen[relative]=(member.size,None)
            else:
                digest=hashlib.sha256();count=0
                with stream:
                    while chunk:=stream.read(1024*1024):
                        count+=len(chunk);digest.update(chunk)
                require(count==member.size,'truncated evidence member')
                seen[relative]=(member.size,digest.hexdigest())
        finish_archive(archive)
    require(prefix is not None and manifest is not None,'missing evidence archive manifest')
    require(set(manifest)=={'schema_version','files_sha256','metadata'}
            and type(manifest['schema_version']) is int and manifest['schema_version']==1
            and isinstance(manifest['files_sha256'],dict) and isinstance(manifest['metadata'],dict),
            'unsupported evidence manifest')
    files=manifest['files_sha256']
    for relative,digest in files.items():
        relative_name(relative);digest_value(digest)
        require(relative!='EVIDENCE.json','reserved manifest listed as an artifact')
    require(bool(files) and set(seen)==set(files)|{'EVIDENCE.json'},'manifest and archived artifacts differ')
    require(all(seen[relative][1]==digest for relative,digest in files.items()),
            'archived artifact hash mismatch during inspection')
    require(sha256(path)==expected_sha256,'evidence archive changed during inspection')
    return prefix,manifest


def extract_verified(path: Path, expected_sha256: str, destination: Path) -> dict:
    prefix,manifest=inspect_archive(path,expected_sha256)
    require(destination.is_dir() and not destination.is_symlink() and not any(destination.iterdir()),
            'evidence extraction requires an empty private directory')
    seen=set()
    with path.open('rb') as raw,gzip.GzipFile(fileobj=raw,mode='rb') as decoded, \
            tarfile.open(fileobj=decoded,mode='r|') as archive:
        for member in archive:
            name=relative_name(member.name)
            require(len(name.parts)>=2 and name.parts[0]==prefix and member.isfile() and not member.issparse(),
                    'archive changed after inspection')
            relative=PurePosixPath(*name.parts[1:]).as_posix()
            require(relative not in seen,'duplicate member during extraction');seen.add(relative)
            stream=archive.extractfile(member);require(stream is not None,'missing archive member bytes')
            if relative=='EVIDENCE.json':
                require(0<=member.size<=MAX_JSON_BYTES,'oversized evidence manifest during extraction')
                with stream: value=checked_json(stream.read(member.size))
                require(value==manifest,'manifest changed after inspection')
                continue
            require(relative in manifest['files_sha256'] and 0<=member.size<=MAX_MEMBER_BYTES,
                    'unlisted or oversized extraction member')
            target=destination/relative;target.parent.mkdir(parents=True,exist_ok=True)
            digest=hashlib.sha256();count=0
            with stream,target.open('xb') as output:
                while chunk:=stream.read(1024*1024):
                    count+=len(chunk);require(count<=member.size,'member exceeded its declared size')
                    digest.update(chunk);output.write(chunk)
            os.chmod(target,0o600)
            require(count==member.size and digest.hexdigest()==manifest['files_sha256'][relative],
                    f'archived artifact hash mismatch: {relative}')
        finish_archive(archive)
    require(seen==set(manifest['files_sha256'])|{'EVIDENCE.json'} and sha256(path)==expected_sha256,
            'archive changed during extraction')
    return manifest


def replay_export(root: Path, spec: dict, output: Path) -> dict:
    required={'label','export','inventory','correspondence','checker_evidence','modules',
              'owned_declarations','dependency_closure_declarations','nanoda_binary_sha256','paranoid_binary_sha256'}
    require(set(spec)==required,'incomplete logical export replay specification')
    nanoda_binary,current_nanoda=verify_nanoda_binary()
    current_official=verify_current_toolchain(toolchain_prefix())
    paranoid_binary=toolchain_prefix()/'bin/leanchecker-paranoid'
    recorded_nanoda=nanoda_pins()['platforms']
    recorded_official=json.loads((ROOT/'scripts/checkers.json').read_text())['platforms']
    require(any(spec['nanoda_binary_sha256']==recorded_nanoda[key]['sha256']
                and spec['paranoid_binary_sha256']==recorded_official[key]['binaries']['leanchecker-paranoid']['sha256']
                for key in recorded_nanoda if key in recorded_official),
            'archived checker pair is not pinned for a supported platform')
    require(type(spec['owned_declarations']) is int and spec['owned_declarations']>0
            and type(spec['dependency_closure_declarations']) is int
            and spec['dependency_closure_declarations']>=spec['owned_declarations'],
            'invalid replay declaration counts')
    label=relative_name(spec['label']).as_posix()
    require('/' not in label and not output.exists(),'invalid or repeated replay output')
    builder=EvidenceBuilder(root)
    export=builder.entry(spec['export']);inventory=builder.entry(spec['inventory'])
    correspondence=builder.entry(spec['correspondence'])
    builder.checker_receipts(spec['checker_evidence'],export,spec['export']['sha256'],
                            spec['nanoda_binary_sha256'],spec['paranoid_binary_sha256'])
    require(isinstance(spec['modules'],dict) and bool(spec['modules']),'missing compiled ownership roots')
    for module,parts in spec['modules'].items():
        require(isinstance(module,str) and module and all(part.isidentifier() for part in module.split('.'))
                and set(parts)=={'source','public','server','private'},'invalid module evidence')
        for entry in parts.values(): builder.entry(entry)
    inv=builder.read_json(inventory)
    require(type(inv.get('schema_version')) is int and inv['schema_version']==2
            and len(inv.get('modules',[]))==len(spec['modules'])
            and set(inv['modules'])==set(spec['modules']),'inventory ownership roots differ')
    audit=coverage(root/export,inv)
    require(audit['logical_declarations']==spec['owned_declarations']
            and audit['dependency_closure_declarations']==spec['dependency_closure_declarations'],
            'logical replay scope differs')
    graph=builder.read_json(correspondence)
    require(graph.get('schema_version')==1 and all(graph.get(key) is True for key in
                ['passed','topological_graph_checked','source_expression_provenance_checked',
                 'separate_export_expression_provenance_checked'])
            and graph.get('owned_declarations')==audit['logical_declarations']
            and graph.get('dependency_closure_declarations')==audit['dependency_closure_declarations']
            and graph.get('modules')==inv['modules'],'archived source correspondence differs')
    output.mkdir(parents=True)
    policies={**NANODA_POLICY,'export_file_path':str(root/export)}
    config=output/'nanoda.json';config.write_text(json.dumps(policies,sort_keys=True,indent=2)+'\n')
    checker_digests={name:sha256(binary) for name,binary in
                     [('nanoda',nanoda_binary),('leanchecker-paranoid',paranoid_binary)]}
    results=[]
    for name,binary,args in [('nanoda',nanoda_binary,[str(config)]),
        ('leanchecker-paranoid',paranoid_binary,['--silent','--from-export',str(root/export)])]:
        inputs={'export_sha256':sha256(root/export),'binary_sha256':sha256(binary)}
        if name=='nanoda': inputs['config_sha256']=sha256(config)
        result=process([str(binary),*args],timeout=1200)
        diagnostic=output/(name+'.log');diagnostic.write_text(result.stdout+result.stderr)
        require(inputs['export_sha256']==sha256(root/export) and inputs['binary_sha256']==sha256(binary)
                and (name!='nanoda' or inputs['config_sha256']==sha256(config)),
                'checker replay inputs changed')
        receipt={'schema_version':1,'checker':name,'exit_code':result.returncode,
                 **inputs,'diagnostic_sha256':sha256(diagnostic)}
        if name=='nanoda':receipt['expected_success']=True
        receipt_path=output/(name+'.receipt.json')
        receipt_path.write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
        require(result.returncode==0,f'{name} rejected replay export: '+result.stdout[-2000:]+result.stderr[-4000:])
        results.append({'checker':name,'receipt_sha256':sha256(receipt_path),
                        'diagnostic_sha256':receipt['diagnostic_sha256'],'status':'passed'})
    require(all(builder.hash(relative)==digest for relative,digest in builder.files.items()),
            'archived evidence changed during replay')
    require(checker_digests=={name:sha256(binary) for name,binary in
                             [('nanoda',nanoda_binary),('leanchecker-paranoid',paranoid_binary)]},
            'pinned checker changed during replay')
    return {'label':label,'owned_declarations':audit['logical_declarations'],
            'dependency_closure_declarations':audit['dependency_closure_declarations'],
            'independent_checker_pins':current_nanoda,'official_checker_pins':current_official,
            'axioms':audit['axioms'],'checks':results,'archived_correspondence_validated':True,
            'fresh_source_correspondence_replayed':False}
