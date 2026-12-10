#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Preserve full platform evidence, and inspect its hash-bound archive."""
from pathlib import Path

from evidence_collect import EvidenceCollector
from evidence import relative_name,digest_value,CHECKER_FILES
from evidence_replay import inspect_archive
from verification import ROOT,package_version,require,source_fingerprint,sha256

RECORDS=('CERTIFICATION.json','VALIDATION.json','EXECUTION_WITNESSES.json','BENCHMARKS.json')


def write_platform_bundle(destination: Path,platform_metadata: dict,expected_source: dict) -> dict:
    require(source_fingerprint()==expected_source,'platform source changed before evidence collection')
    collector=EvidenceCollector(ROOT)
    metadata=collector.collect_local()
    require(set(platform_metadata)=={'system','machine','distribution'}
            and platform_metadata['system']=='Linux','invalid platform evidence metadata')
    metadata.update(platform_metadata)
    require(metadata['source_fingerprint_sha256']==expected_source['sha256'],
            'platform collector belongs to another source snapshot')
    architecture=platform_metadata['machine']
    require(architecture in {'aarch64','x86_64'},'unsupported platform evidence architecture')
    prefix=f'provenchance-{package_version()}-{architecture}-{expected_source["sha256"][:12]}-evidence'
    result=collector.builder.write(Path(destination)/(prefix+'.tar.gz'),prefix,metadata)
    require(source_fingerprint()==expected_source,'platform source changed during evidence collection')
    return {'file_name':Path(result['path']).name,'sha256':result['sha256'],
            'bytes':result['bytes'],'artifacts':result['artifacts'],
            'logical_exports':len(collector.specifications)}


def verify_platform_bundle(directory: Path,entry: dict,current: dict,records: dict) -> dict:
    require(isinstance(entry,dict) and set(entry)=={'file_name','sha256','bytes','artifacts','logical_exports'},
            'full platform artifact evidence is missing or incomplete')
    name=relative_name(entry['file_name'])
    require(len(name.parts)==1 and name.name.endswith('-evidence.tar.gz'),
            'platform evidence archive path escapes its directory')
    digest_value(entry['sha256'])
    require(all(type(entry[field]) is int and entry[field]>0
                for field in ['bytes','artifacts','logical_exports']),'invalid platform artifact counts')
    archive=Path(directory)/name
    require(archive.is_file() and not archive.is_symlink() and archive.stat().st_size==entry['bytes'],
            'platform evidence archive is missing, symlinked, or has another size')
    _,manifest=inspect_archive(archive,entry['sha256'])
    require(len(manifest['files_sha256'])==entry['artifacts'],'platform artifact count differs from its archive')
    require(set(records)==set(RECORDS),'platform summary records are missing')
    for record_name,record in records.items():
        require(type(record.get('schema_version')) is int and record['schema_version']==1
                and record.get('status')=='passed' and record.get('source_fingerprint')==current,
                f'platform summary is stale or incomplete: {record_name}')
        require(manifest['files_sha256'].get('docs/'+record_name)==sha256(Path(directory)/record_name),
                f'platform archive omits or changes its summary: {record_name}')
    metadata=manifest['metadata'];specifications=metadata.get('exports')
    require(metadata.get('source_fingerprint_sha256')==current['sha256']
            and metadata.get('system')=='Linux' and metadata.get('machine') in {'aarch64','x86_64'},
            'platform artifact archive belongs to another source or operating system')
    certification=records['CERTIFICATION.json'];validation=records['VALIDATION.json']
    witnesses=records['EXECUTION_WITNESSES.json']['witnesses']
    native_platform=validation.get('platform',{})
    require(native_platform.get('system')=='Linux'
            and native_platform.get('machine')==metadata['machine'],
            'platform archive architecture differs from native validation')
    require(metadata.get('logical_modules')==certification['module_count']
            and metadata.get('native_executions')==len(witnesses)
            and metadata.get('native_executables_sha256')==validation['native_executable_sha256'],
            'platform artifact archive omits logical or native execution coverage')
    require(isinstance(specifications,list) and len(specifications)==entry['logical_exports']
            and len(specifications)==len(certification['groups'])+len(witnesses)
            and all(isinstance(spec,dict) and isinstance(spec.get('label'),str) for spec in specifications)
            and len({spec['label'] for spec in specifications})==len(specifications),
            'platform artifact archive omits or duplicates complete export scopes')
    def bound(value):
        require(isinstance(value,dict) and set(value)=={'path','sha256'},'incomplete platform artifact entry')
        relative_name(value['path']);digest_value(value['sha256'])
        require(manifest['files_sha256'].get(value['path'])==value['sha256'],
                'platform archive omits or changes a bound artifact')
    expected={group['name']:(group['logical_declarations'],group['dependency_closure_declarations'],
                           group['modules'],group['export_sha256'],group['inventory_sha256'],
                           group['source_export_correspondence']['report_sha256'],group['checker_evidence'])
              for group in certification['groups']}
    expected.update({'native-'+witness['label']:(witness['logical_declarations'],
                    witness['source_export_correspondence']['dependency_closure_declarations'],
                    witness['source_export_correspondence']['modules'],witness['export_sha256'],
                    witness['inventory_sha256'],witness['correspondence_sha256'],witness['checker_evidence'])
                    for witness in witnesses})
    require(len(expected)==len(specifications) and set(expected)=={spec['label'] for spec in specifications},
            'platform archive has different logical export labels')
    for spec in specifications:
        require(set(spec)=={'label','export','inventory','correspondence','checker_evidence','modules',
                           'owned_declarations','dependency_closure_declarations',
                           'nanoda_binary_sha256','paranoid_binary_sha256'},'incomplete platform export scope')
        owned,closure,modules,export_digest,inventory_digest,graph_digest,checker=expected[spec['label']]
        require(spec['owned_declarations']==owned and spec['dependency_closure_declarations']==closure
                and set(spec['modules'])==set(modules) and spec['checker_evidence']==checker
                and spec['export']['sha256']==export_digest and spec['inventory']['sha256']==inventory_digest
                and spec['correspondence']['sha256']==graph_digest,'platform export differs from its checked scope')
        for field in ['export','inventory','correspondence']:bound(spec[field])
        require(set(spec['checker_evidence'])==CHECKER_FILES,'platform archive omitted a checker receipt')
        for value in spec['checker_evidence'].values():bound(value)
        for parts in spec['modules'].values():
            require(set(parts)=={'source','public','private','server'},'platform archive omitted a compiled module part')
            for value in parts.values():bound(value)
    controls=certification.get('negative_controls',{})
    for family in ['kernel_control_evidence','source_contract_evidence']:
        require(isinstance(controls.get(family),dict) and bool(controls[family]),
                'platform archive omitted actual kernel or source controls')
        for value in controls[family].values():bound(value)
    for witness in witnesses:
        require(bool(witness.get('negative_control_evidence')),'platform archive omitted native negative controls')
        for value in witness['negative_control_evidence'].values():
            for field in ['source','diagnostic']:bound({'path':value[field],'sha256':value[field+'_sha256']})
    for executable,digest in validation['native_executable_sha256'].items():
        require(manifest['files_sha256'].get('.lake/build/bin/'+executable)==digest,
                'platform artifact archive omits or changes a native executable')
    return manifest
