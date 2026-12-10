#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Collector guard tests use synthetic metadata, never certification evidence."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import evidence_collect as collect
from evidence import NANODA_POLICY
from verification import sha256


class CollectorTests(unittest.TestCase):
    def setUp(self):
        self.directory=tempfile.TemporaryDirectory(prefix='collector-tests-',dir='.lake')
        self.root=Path(self.directory.name).resolve()
        self.current={'sha256':'4'*64,'files':{}}
        self.nano={'binary':{'sha256':'1'*64}}
        self.official={'binaries':{'leanchecker-paranoid':{'sha256':'2'*64}}}
        patches=[patch.object(collect,'ROOT',self.root),
                 patch.object(collect,'source_fingerprint',return_value=self.current),
                 patch.object(collect,'verify_binary',return_value=(None,self.nano)),
                 patch.object(collect,'toolchain_prefix',return_value=Path('/synthetic-unit-fixture')),
                 patch.object(collect,'verify_current_toolchain',return_value=self.official)]
        self.patchers=patches
        for item in patches:item.start()
        self.collector=collect.EvidenceCollector(self.root)
        self.arguments=self.scope()
        self.native_digest=self.file('.lake/build/bin/provenchance',b'SYNTHETIC UNIT EXECUTABLE')['sha256']
        self.exporter_digest=self.file('.lake/build/bin/stochastic_export',b'SYNTHETIC UNIT EXPORTER')['sha256']

    def tearDown(self):
        for item in reversed(self.patchers):item.stop()
        self.directory.cleanup()

    def file(self,name,value):
        path=self.root/name;path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(value if isinstance(value,bytes) else json.dumps(value).encode())
        return {'path':name,'sha256':sha256(path)}

    def scope(self):
        base='.lake/certification/sample.execution'
        export=self.file(base+'.ndjson',b'SYNTHETIC UNIT METADATA; NOT A LEAN EXPORT\n')
        inventory=self.file(base+'.inventory.json',{'schema_version':2,'modules':['Fixture'],
                                                   'declarations':[{'name':'unit_fixture'}]})
        graph={'schema_version':1,'modules':['Fixture'],'passed':True,'topological_graph_checked':True,
               'source_expression_provenance_checked':True,'separate_export_expression_provenance_checked':True,
               'owned_declarations':1,'dependency_closure_declarations':7}
        correspondence=self.file(base+'.correspondence.json',graph)
        modules={'Fixture':{'source':self.file(base+'.lean',b'UNIT SOURCE FIXTURE\n'),
                           **{part:self.file(base+'.Fixture.olean'+suffix,part.encode())
                              for part,suffix in collect.PARTS.items()}}}
        config=self.file(base+'.nanoda.json',{**NANODA_POLICY,'export_file_path':'/unit/'+Path(export['path']).name})
        nano_log=self.file(base+'.nanoda.log',b'unit fixture, not an actual checker execution')
        paranoid_log=self.file(base+'.paranoid.log',b'unit fixture, not an actual checker execution')
        nano_receipt={'schema_version':1,'checker':'nanoda','exit_code':0,'expected_success':True,
                      'export_sha256':export['sha256'],'binary_sha256':'1'*64,
                      'config_sha256':config['sha256'],'diagnostic_sha256':nano_log['sha256']}
        paranoid_receipt={'schema_version':1,'checker':'leanchecker-paranoid','exit_code':0,
                          'export_sha256':export['sha256'],'binary_sha256':'2'*64,
                          'diagnostic_sha256':paranoid_log['sha256']}
        checker={'nanoda_config':config,'nanoda_diagnostic':nano_log,'paranoid_diagnostic':paranoid_log,
                 'nanoda_receipt':self.file(base+'.nanoda.receipt.json',nano_receipt),
                 'paranoid_receipt':self.file(base+'.paranoid.receipt.json',paranoid_receipt)}
        return ['sample',export,inventory,correspondence,checker,modules,1,7]

    def witness(self):
        _,export,inventory,correspondence,checker,modules,owned,_=self.arguments
        parts=modules['Fixture'];graph=json.loads((self.root/correspondence['path']).read_text())
        controls={}
        for name in ['altered_output','altered_generator_state']:
            source=self.file('.lake/certification/sample.'+name+'.negative.lean',b'UNIT NEGATIVE SOURCE\n')
            diagnostic=self.file('.lake/certification/sample.'+name+'.negative.log',
                                 b'Tactic `decide` proved that the proposition is false\n')
            controls[name]={'source':source['path'],'source_sha256':source['sha256'],
                            'diagnostic':diagnostic['path'],'diagnostic_sha256':diagnostic['sha256']}
        trace=self.file('.lake/certification/sample.trace.json',{'scope':'synthetic unit metadata'})
        data=self.file('examples/input.txt',b'unit input')
        self.current['files'][data['path']]=data['sha256']
        return {'label':'sample','nanoda':'passed','lean_kernel':'passed','independent_checker_pins':self.nano,
                'native_executable_sha256':self.native_digest,'source_fingerprint':self.current,
                'native_executables_sha256':{'provenchance':self.native_digest,'stochastic_export':self.exporter_digest},
                'exporter_sha256':self.exporter_digest,
                'generated_module_sources_sha256':{'Fixture':parts['source']['sha256']},
                'compiled_module_part_evidence':{'Fixture.olean'+suffix:parts[part]
                                                for part,suffix in collect.PARTS.items()},
                'compiled_module_parts_sha256':{'Fixture.olean'+suffix:parts[part]['sha256']
                                                for part,suffix in collect.PARTS.items()},
                'source_export_correspondence':graph,'lean_source_sha256':parts['source']['sha256'],
                'export_sha256':export['sha256'],'inventory_sha256':inventory['sha256'],
                'correspondence_sha256':correspondence['sha256'],'checker_evidence':checker,
                'logical_declarations':owned,'altered_output_rejected':True,
                'altered_generator_state_rejected':True,'negative_control_evidence':controls,
                'trace_sha256':trace['sha256'],'input_path':data['path'],'input_sha256':data['sha256']}

    def test_complete_scope_binds_source_and_three_compiled_parts(self):
        specification=self.collector.logical_spec(*self.arguments)
        self.assertEqual(specification['owned_declarations'],1)
        for entry in self.arguments[5]['Fixture'].values():
            self.assertEqual(self.collector.builder.files[entry['path']],entry['sha256'])

    def test_another_root_cannot_borrow_current_project_fingerprint(self):
        with self.assertRaisesRegex(RuntimeError,'current project root'):
            collect.EvidenceCollector(self.root/'other')

    def test_missing_private_part_is_rejected(self):
        del self.arguments[5]['Fixture']['private']
        with self.assertRaisesRegex(RuntimeError,'compiled module part'):
            self.collector.logical_spec(*self.arguments)

    def test_changed_source_is_rejected(self):
        entry=self.arguments[5]['Fixture']['source'];(self.root/entry['path']).write_bytes(b'changed source')
        with self.assertRaisesRegex(RuntimeError,'evidence changed'):
            self.collector.logical_spec(*self.arguments)

    def test_duplicate_scope_cannot_hide_an_export(self):
        self.collector.logical_spec(*self.arguments)
        with self.assertRaisesRegex(RuntimeError,'duplicate logical'):
            self.collector.logical_spec(*self.arguments)

    def test_boolean_declaration_count_is_rejected(self):
        self.arguments[-2]=True
        with self.assertRaisesRegex(RuntimeError,'declaration counts'):
            self.collector.logical_spec(*self.arguments)

    def test_another_inventory_scope_is_rejected_even_when_rehashed(self):
        entry=self.arguments[2]
        self.arguments[2]=self.file(entry['path'],{'schema_version':2,'modules':['Other'],'declarations':[{}]})
        with self.assertRaisesRegex(RuntimeError,'ownership roots'):
            self.collector.logical_spec(*self.arguments)

    def test_missing_separate_source_graph_is_rejected_even_when_rehashed(self):
        entry=self.arguments[3];value=json.loads((self.root/entry['path']).read_text())
        value['separate_export_expression_provenance_checked']=False
        self.arguments[3]=self.file(entry['path'],value)
        with self.assertRaisesRegex(RuntimeError,'correspondence'):
            self.collector.logical_spec(*self.arguments)

    def test_complete_native_family_binds_trace_input_and_negative_diagnostics(self):
        witness=self.witness();self.collector.collect_witness(witness,self.native_digest)
        for entry in witness['negative_control_evidence'].values():
            self.assertIn(entry['source'],self.collector.builder.files)
            self.assertIn(entry['diagnostic'],self.collector.builder.files)
        self.assertIn(witness['input_path'],self.collector.builder.files)
        self.assertIn('.lake/certification/sample.trace.json',self.collector.builder.files)

    def test_changed_native_binary_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError,'another executable'):
            self.collector.collect_witness(self.witness(),'5'*64)

    def test_missing_native_binary_cannot_borrow_the_validation_hash(self):
        witness=self.witness();del witness['native_executable_sha256']
        with self.assertRaisesRegex(RuntimeError,'another executable'):
            self.collector.collect_witness(witness,self.native_digest)

    def test_missing_native_source_cannot_borrow_the_project_fingerprint(self):
        witness=self.witness();del witness['source_fingerprint']
        with self.assertRaisesRegex(RuntimeError,'another source snapshot'):
            self.collector.collect_witness(witness,self.native_digest)

    def test_missing_exporter_hash_is_rejected(self):
        witness=self.witness();del witness['exporter_sha256']
        with self.assertRaisesRegex(RuntimeError,'exporter binding'):
            self.collector.collect_witness(witness,self.native_digest)

    def test_substituted_exporter_artifact_is_rejected(self):
        witness=self.witness()
        self.file('.lake/build/bin/stochastic_export',b'SUBSTITUTED UNIT EXPORTER')
        with self.assertRaisesRegex(RuntimeError,'evidence changed'):
            self.collector.collect_witness(witness,self.native_digest)

    def test_false_control_cannot_pass_through_missing_import(self):
        witness=self.witness();entry=witness['negative_control_evidence']['altered_output']
        changed=self.file(entry['diagnostic'],b'failed to import missing helper\n')
        entry['diagnostic_sha256']=changed['sha256']
        with self.assertRaisesRegex(RuntimeError,'unrelated to a false claim'):
            self.collector.collect_witness(witness,self.native_digest)

    def test_individual_native_record_cannot_disagree_with_canonical_witness(self):
        witness=self.witness();changed=copy.deepcopy(witness);changed['trace_sha256']='6'*64
        self.file('.lake/certification/sample.record.json',changed)
        with self.assertRaisesRegex(RuntimeError,'canonical witness'):
            self.collector.collect_witness(witness,self.native_digest)

    def test_boolean_record_version_is_rejected(self):
        path='docs/CERTIFICATION.json'
        self.file(path,{'schema_version':True,'status':'passed','source_fingerprint':self.current})
        with self.assertRaisesRegex(RuntimeError,'incomplete or stale'):
            self.collector.record(path)


if __name__=='__main__':unittest.main(verbosity=2)
