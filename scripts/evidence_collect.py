#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Collect complete, source-bound evidence for local logical/native checks."""
from __future__ import annotations

import json
from pathlib import Path
import re

from evidence import EvidenceBuilder,relative_name
from verification import require,source_fingerprint,sha256,ROOT
from nanoda import verify_binary
from checkers import verify_current_toolchain
from certify import toolchain_prefix
from execution import false_claim_diagnostic
from memory_evidence import collect as collect_memory_evidence

CERTIFICATION_DIRECTORY='.lake/certification/'
PARTS={'public':'','private':'.private','server':'.server'}


class EvidenceCollector:
    def __init__(self,root: Path):
        require(Path(root).resolve()==ROOT.resolve(),
                'evidence collector must use the current project root')
        self.builder=EvidenceBuilder(root)
        self.root=Path(root)
        self.specifications=[]
        self.current=source_fingerprint()
        _,self.nanoda=verify_binary()
        self.official=verify_current_toolchain(toolchain_prefix())

    def checked_entry(self,path: str,digest: str) -> dict:
        self.builder.add(path,digest)
        return {'path':path,'sha256':digest}

    def record(self,path: str) -> dict:
        self.checked_entry(path,sha256(self.root/relative_name(path)))
        value=self.builder.read_json(path)
        require(type(value.get('schema_version')) is int and value['schema_version']==1 and value.get('status')=='passed'
                and value.get('source_fingerprint')==self.current,
                f'certification record is incomplete or stale: {path}')
        return value

    def logical_spec(self,label: str,export: dict,inventory: dict,correspondence: dict,
                     checker_evidence: dict,modules: dict,owned: int,closure: int) -> dict:
        require(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*',label) is not None,
                'invalid evidence export label')
        require(all(spec['label']!=label for spec in self.specifications),'duplicate logical export label')
        require(type(owned) is int and type(closure) is int and 0<owned<=closure,
                'invalid logical evidence declaration counts')
        require(bool(modules),'logical evidence has no owned modules')
        self.builder.checker_receipts(checker_evidence,export['path'],export['sha256'],
            self.nanoda['binary']['sha256'],self.official['binaries']['leanchecker-paranoid']['sha256'])
        self.builder.entry(inventory);self.builder.entry(correspondence)
        for parts in modules.values():
            require(set(parts)=={'source',*PARTS},'missing compiled module part')
            for entry in parts.values():self.builder.entry(entry)
        inv=self.builder.read_json(inventory['path']);graph=self.builder.read_json(correspondence['path'])
        require(type(inv.get('schema_version')) is int and inv['schema_version']==2 and len(inv.get('modules',[]))==len(modules)
                and set(inv['modules'])==set(modules) and len(inv.get('declarations',[]))==owned,
                'logical inventory differs from the requested ownership roots')
        require(type(graph.get('schema_version')) is int and graph['schema_version']==1 and all(graph.get(key) is True for key in
            ['passed','topological_graph_checked','source_expression_provenance_checked',
             'separate_export_expression_provenance_checked']) and graph.get('modules')==inv['modules']
            and graph.get('owned_declarations')==owned and graph.get('dependency_closure_declarations')==closure,
            'logical correspondence differs from the requested scope')
        specification={'label':label,'export':export,'inventory':inventory,'correspondence':correspondence,
             'checker_evidence':checker_evidence,'modules':modules,'owned_declarations':owned,
             'dependency_closure_declarations':closure,'nanoda_binary_sha256':self.nanoda['binary']['sha256'],
             'paranoid_binary_sha256':self.official['binaries']['leanchecker-paranoid']['sha256']}
        self.specifications.append(specification)
        return specification

    def collect_logical(self,certification: dict) -> None:
        require(certification.get('independent_kernel',{}).get('independent_checker_pins')==self.nanoda
                and certification['independent_kernel'].get('official_checker_pins')==self.official,
                'logical checker package differs from the installed pins')
        compiled=certification.get('compiled_module_parts_sha256',{})
        ownership=[module for group in certification['groups'] for module in group['modules']]
        require(len(ownership)==len(set(ownership)), 'duplicate global module ownership')
        require(set(compiled)=={module for group in certification['groups'] for module in group['modules']},
                'global compiled module ownership differs')
        for group in certification['groups']:
            require(group.get('nanoda')=='passed' and group.get('lean_kernel_from_export')=='passed',
                    'logical export was not accepted by both kernels')
            label=group['name'];modules={}
            for module in group['modules']:
                relative=module.replace('.','/')
                source=relative+'.lean'
                require(source in self.current['files'] and set(compiled[module])==set(PARTS),
                        'global module source or compiled parts are missing')
                modules[module]={'source':self.checked_entry(source,self.current['files'][source]),
                    **{part:self.checked_entry('.lake/build/lib/lean/'+relative+'.olean'+suffix,
                                               compiled[module][part]) for part,suffix in PARTS.items()}}
            self.logical_spec(label,
                self.checked_entry(CERTIFICATION_DIRECTORY+label+'.ndjson',group['export_sha256']),
                self.checked_entry(CERTIFICATION_DIRECTORY+label+'.inventory.json',group['inventory_sha256']),
                self.checked_entry(CERTIFICATION_DIRECTORY+label+'.correspondence.json',
                                   group['source_export_correspondence']['report_sha256']),
                group.get('checker_evidence',{}),modules,group['logical_declarations'],
                group['dependency_closure_declarations'])
        controls=certification.get('negative_controls',{})
        require(all(controls.get(key) is True for key in ['valid_export_accepted','ill_typed_proof_rejected',
            'unused_forbidden_axiom_rejected','different_valid_statement_passed_kernels_and_rejected_by_correspondence',
            'valid_weakened_source_passed_kernels_and_rejected_by_reviewed_contract']),
            'logical negative controls did not pass')
        for family in ['kernel_control_evidence','source_contract_evidence']:
            evidence=controls.get(family)
            require(isinstance(evidence,dict) and bool(evidence),f'actual {family} is missing')
            for entry in evidence.values():self.builder.entry(entry)

    def collect_witness(self,witness: dict,native_sha256: str) -> None:
        require(witness.get('nanoda')=='passed' and witness.get('lean_kernel')=='passed'
                and witness.get('independent_checker_pins')==self.nanoda,
                'native witness used another checker or did not pass')
        require(witness.get('native_executable_sha256')==native_sha256,
                'native witness belongs to another executable')
        require(witness.get('source_fingerprint')==self.current,
                'native witness belongs to another source snapshot')
        binaries=witness.get('native_executables_sha256')
        require(isinstance(binaries,dict) and set(binaries)=={'provenchance','stochastic_export'}
                and binaries['provenchance']==native_sha256
                and witness.get('exporter_sha256')==binaries['stochastic_export'],
                'native witness is missing its source exporter binding')
        for name,digest in binaries.items():self.checked_entry('.lake/build/bin/'+name,digest)
        label=witness['label'];require(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*',label) is not None,'invalid native label')
        sources=witness.get('generated_module_sources_sha256',{})
        parts=witness.get('compiled_module_part_evidence',{})
        hashes=witness.get('compiled_module_parts_sha256',{})
        graph=witness['source_export_correspondence'];order=graph['modules']
        require(bool(order) and len(set(order))==len(order) and set(order)==set(sources)
                and len(parts)==3*len(order) and set(parts)==set(hashes),
                'native helper sources or compiled parts are missing')
        modules={}
        for module in order:
            require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',module) is not None,'invalid native helper module')
            source=label+'.execution'+('' if module==order[-1] else '.'+module)+'.lean'
            modules[module]={'source':self.checked_entry(CERTIFICATION_DIRECTORY+source,sources[module])}
            for part,suffix in PARTS.items():
                name=module+'.olean'+suffix;entry=parts[name]
                require(entry=={'path':CERTIFICATION_DIRECTORY+label+'.execution.'+name,'sha256':hashes[name]},
                        'native compiled part belongs to another module or artifact family')
                modules[module][part]=entry
        require(witness['lean_source_sha256']==sources[order[-1]],'native root source differs')
        self.logical_spec('native-'+label,
            self.checked_entry(CERTIFICATION_DIRECTORY+label+'.execution.ndjson',witness['export_sha256']),
            self.checked_entry(CERTIFICATION_DIRECTORY+label+'.execution.inventory.json',witness['inventory_sha256']),
            self.checked_entry(CERTIFICATION_DIRECTORY+label+'.execution.correspondence.json',witness['correspondence_sha256']),
            witness.get('checker_evidence',{}),modules,witness['logical_declarations'],graph['dependency_closure_declarations'])
        controls={name.removesuffix('_rejected') for name,value in witness.items()
                  if name.startswith('altered_') and name.endswith('_rejected') and value is True}
        evidence=witness.get('negative_control_evidence',{})
        require(len(controls)>=2 and set(evidence)==controls,'actual native negative controls are missing')
        for control,entry in evidence.items():
            for field,suffix in [('source','lean'),('diagnostic','log')]:
                require(entry[field]==CERTIFICATION_DIRECTORY+label+'.'+control+'.negative.'+suffix,
                        'native negative control belongs to another artifact family')
                self.checked_entry(entry[field],entry[field+'_sha256'])
            diagnostic=(self.root/entry['diagnostic']).read_text()
            require(false_claim_diagnostic(diagnostic,control),'native tampering diagnostic is unrelated to a false claim')
        trace_digest=witness.get('trace_sha256',witness.get('native_trace_sha256'))
        require(isinstance(trace_digest,str),'missing native execution trace digest')
        candidates=[CERTIFICATION_DIRECTORY+label+suffix for suffix in
                    ['.trace.json','.execution.json','.native-bit-trace.json']]
        matching=[path for path in candidates if (self.root/path).is_file() and sha256(self.root/path)==trace_digest]
        require(len(matching)==1,'native trace is missing or ambiguous')
        self.checked_entry(matching[0],trace_digest)
        if 'input_sha256' in witness:
            explicit=witness.get('input_path',witness.get('input'))
            if explicit is not None:
                self.checked_entry(explicit,witness['input_sha256'])
            else:
                matches=[name for name,digest in self.current['files'].items()
                         if name.startswith('examples/') and digest==witness['input_sha256']]
                require(bool(matches),'native input is not available as a bound source artifact')
                for name in matches:self.checked_entry(name,witness['input_sha256'])
        record= CERTIFICATION_DIRECTORY+label+'.record.json'
        if (self.root/record).exists():
            self.checked_entry(record,sha256(self.root/record))
            require(self.builder.read_json(record)==witness,'individual native record differs from the canonical witness')

    def collect_local(self) -> dict:
        for name,digest in self.current['files'].items():
            self.checked_entry(name,digest)
        certification=self.record('docs/CERTIFICATION.json')
        validation=self.record('docs/VALIDATION.json')
        executions=self.record('docs/EXECUTION_WITNESSES.json')
        benchmarks=self.record('docs/BENCHMARKS.json')
        require(validation.get('certification_sha256')==self.builder.files['docs/CERTIFICATION.json']
                and validation.get('execution_witnesses_sha256')==self.builder.files['docs/EXECUTION_WITNESSES.json'],
                'validation does not bind the current certificates')
        memory = validation.get('memory_guard_controls')
        require(isinstance(memory, dict) and validation.get('memory_guard_control_cases') == 8,
                'validation omitted the actual memory controls')
        collected = collect_memory_evidence(self.builder, memory['path'], self.current)
        require(collected == memory, 'memory control evidence differs from validation')
        self.collect_logical(certification)
        binaries=validation['native_executable_sha256']
        require(set(binaries)=={'provenchance','stochastic_tests','stochastic_export'},'native executable coverage differs')
        for name,digest in binaries.items():self.checked_entry('.lake/build/bin/'+name,digest)
        for witness in executions['witnesses']:self.collect_witness(witness,binaries['provenchance'])
        require(len(executions['witnesses'])==validation['independently_checked_native_executions'],
                'native witness count differs from full validation')
        require(source_fingerprint()==self.current,'source changed during complete evidence collection')
        return {'source_fingerprint_sha256':self.current['sha256'],'exports':self.specifications,
                'logical_modules':certification['module_count'],
                'native_executions':len(executions['witnesses']),
                'native_executables_sha256':binaries,'benchmark_workloads':len(benchmarks['workloads']),
                'scope':'Complete local logical and native verification artifacts; publication and mathematical scope remain explicit.'}
