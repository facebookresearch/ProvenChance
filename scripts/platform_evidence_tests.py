#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Platform archive guard tests; fixtures do not represent certified code."""
import copy
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
import evidence_collect_tests as collector_tests
from platform_evidence import verify_platform_bundle
from verification import sha256


class PlatformEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.fixture=collector_tests.CollectorTests('test_complete_scope_binds_source_and_three_compiled_parts')
        self.fixture.setUp()
        self.root=self.fixture.root;self.current=self.fixture.current
        self.collector=self.fixture.collector
        spec=self.collector.logical_spec(*self.fixture.arguments)
        self.witness=self.fixture.witness()
        self.collector.collect_witness(self.witness,self.fixture.native_digest)
        control=self.fixture.file('.lake/certification/unit-control.json',{'scope':'synthetic unit control'})
        self.collector.builder.entry(control)
        binaries={}
        for name in ['provenchance','stochastic_tests','stochastic_export']:
            relative='.lake/build/bin/'+name
            if (self.root/relative).exists():
                entry={'path':relative,'sha256':sha256(self.root/relative)}
            else:
                entry=self.fixture.file(relative,b'SYNTHETIC UNIT FILE; NOT AN EXECUTABLE\n'+name.encode())
            self.collector.builder.entry(entry);binaries[name]=entry['sha256']
        common={'schema_version':1,'status':'passed','source_fingerprint':self.current}
        group={'name':spec['label'],'modules':list(spec['modules']),
               'logical_declarations':spec['owned_declarations'],
               'dependency_closure_declarations':spec['dependency_closure_declarations'],
               'export_sha256':spec['export']['sha256'],'inventory_sha256':spec['inventory']['sha256'],
               'source_export_correspondence':{'report_sha256':spec['correspondence']['sha256']},
               'checker_evidence':spec['checker_evidence']}
        self.records={'CERTIFICATION.json':{**common,'module_count':1,'groups':[group],
                           'negative_controls':{'kernel_control_evidence':{'unit':control},
                                                'source_contract_evidence':{'unit':control}}},
                      'VALIDATION.json':{**common,'native_executable_sha256':binaries,
                                         'platform':{'system':'Linux','machine':'aarch64'}},
                      'EXECUTION_WITNESSES.json':{**common,'witnesses':[self.witness]},
                      'BENCHMARKS.json':{**common,'workloads':[]}}
        self.metadata={'source_fingerprint_sha256':self.current['sha256'],'system':'Linux','machine':'aarch64',
                       'logical_modules':1,'native_executions':1,'native_executables_sha256':binaries,
                       'benchmark_workloads':0,'exports':self.collector.specifications,
                       'scope':'SYNTHETIC UNIT METADATA; NO CERTIFICATION CLAIM'}

    def tearDown(self):self.fixture.tearDown()

    def package(self):
        for name,record in self.records.items():
            self.collector.builder.entry(self.fixture.file('docs/'+name,record))
        directory=self.root/'platform';directory.mkdir()
        for name,record in self.records.items():self.fixture.file('platform/'+name,record)
        result=self.collector.builder.write(directory/'unit-evidence.tar.gz','unit-evidence',self.metadata)
        entry={'file_name':Path(result['path']).name,'sha256':result['sha256'],'bytes':result['bytes'],
               'artifacts':result['artifacts'],'logical_exports':len(self.metadata['exports'])}
        return directory,entry

    def test_complete_bundle_is_bound_to_all_summaries_and_exports(self):
        directory,entry=self.package()
        manifest=verify_platform_bundle(directory,entry,self.current,self.records)
        self.assertEqual(len(manifest['metadata']['exports']),2)
        self.assertIn('.lake/build/bin/provenchance',manifest['files_sha256'])

    def test_summary_only_archive_cannot_be_accepted_as_full_evidence(self):
        self.collector.builder.files.clear()
        directory,entry=self.package()
        with self.assertRaisesRegex(RuntimeError,'bound artifact'):
            verify_platform_bundle(directory,entry,self.current,self.records)

    def test_missing_private_module_is_rejected_even_with_new_archive_digest(self):
        path=self.metadata['exports'][0]['modules']['Fixture']['private']['path']
        del self.collector.builder.files[path]
        directory,entry=self.package()
        with self.assertRaisesRegex(RuntimeError,'bound artifact'):
            verify_platform_bundle(directory,entry,self.current,self.records)

    def test_missing_checker_receipt_is_rejected_even_with_new_archive_digest(self):
        path=self.metadata['exports'][0]['checker_evidence']['paranoid_receipt']['path']
        del self.collector.builder.files[path]
        directory,entry=self.package()
        with self.assertRaisesRegex(RuntimeError,'bound artifact'):
            verify_platform_bundle(directory,entry,self.current,self.records)

    def test_changed_native_binary_metadata_is_rejected(self):
        self.metadata['native_executables_sha256']=dict(self.metadata['native_executables_sha256'])
        self.metadata['native_executables_sha256']['provenchance']='0'*64
        directory,entry=self.package()
        with self.assertRaisesRegex(RuntimeError,'native execution coverage'):
            verify_platform_bundle(directory,entry,self.current,self.records)

    def test_missing_native_export_is_rejected(self):
        self.metadata['exports']=self.metadata['exports'][:1]
        directory,entry=self.package()
        with self.assertRaisesRegex(RuntimeError,'complete export scopes'):
            verify_platform_bundle(directory,entry,self.current,self.records)

    def test_another_native_architecture_is_rejected(self):
        self.records['VALIDATION.json']['platform']['machine']='x86_64'
        directory,entry=self.package()
        with self.assertRaisesRegex(RuntimeError,'architecture'):
            verify_platform_bundle(directory,entry,self.current,self.records)

    def test_missing_source_contract_control_evidence_is_rejected(self):
        self.records['CERTIFICATION.json']['negative_controls']['source_contract_evidence']={}
        directory,entry=self.package()
        with self.assertRaisesRegex(RuntimeError,'actual kernel or source controls'):
            verify_platform_bundle(directory,entry,self.current,self.records)

    def test_another_export_digest_is_rejected(self):
        self.metadata['exports']=copy.deepcopy(self.metadata['exports'])
        self.metadata['exports'][0]['export']['sha256']='5'*64
        directory,entry=self.package()
        with self.assertRaisesRegex(RuntimeError,'checked scope'):
            verify_platform_bundle(directory,entry,self.current,self.records)

    def test_archive_path_escape_is_rejected(self):
        directory,entry=self.package();entry['file_name']='../unit-evidence.tar.gz'
        with self.assertRaises(RuntimeError):verify_platform_bundle(directory,entry,self.current,self.records)

    def test_boolean_artifact_count_is_rejected(self):
        directory,entry=self.package();entry['artifacts']=True
        with self.assertRaisesRegex(RuntimeError,'artifact counts'):
            verify_platform_bundle(directory,entry,self.current,self.records)


if __name__=='__main__':unittest.main(verbosity=2)
