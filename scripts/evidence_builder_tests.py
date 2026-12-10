#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
import gzip
import hashlib
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import tracemalloc
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
from evidence import EvidenceBuilder,HashingReader,NANODA_POLICY
from verification import sha256


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.directory=tempfile.TemporaryDirectory(prefix='evidence-tests-',dir='.lake')
        self.root=Path(self.directory.name)
        (self.root/'.lake/certification').mkdir(parents=True)
        self.builder=EvidenceBuilder(self.root)

    def tearDown(self):
        self.directory.cleanup()

    def file(self,name,contents):
        path=self.root/name;path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(contents)
        return {'path':name,'sha256':sha256(path)}

    def receipts(self):
        export=self.file('.lake/certification/proof.ndjson',b'export\n')
        config={**NANODA_POLICY,'export_file_path':'/source/.lake/certification/proof.ndjson'}
        cfg=self.file('.lake/certification/proof.nanoda.json',json.dumps(config).encode())
        nano_log=self.file('.lake/certification/proof.nanoda.log',b'accepted\n')
        paranoid_log=self.file('.lake/certification/proof.paranoid.log',b'')
        nano={'schema_version':1,'checker':'nanoda','exit_code':0,'expected_success':True,
              'export_sha256':export['sha256'],'binary_sha256':'1'*64,
              'config_sha256':cfg['sha256'],'diagnostic_sha256':nano_log['sha256']}
        paranoid={'schema_version':1,'checker':'leanchecker-paranoid','exit_code':0,
                  'export_sha256':export['sha256'],'binary_sha256':'2'*64,
                  'diagnostic_sha256':paranoid_log['sha256']}
        evidence={'nanoda_config':cfg,'nanoda_diagnostic':nano_log,'paranoid_diagnostic':paranoid_log,
                  'nanoda_receipt':self.file('.lake/certification/proof.nanoda.receipt.json',json.dumps(nano).encode()),
                  'paranoid_receipt':self.file('.lake/certification/proof.paranoid.receipt.json',json.dumps(paranoid).encode())}
        return export,evidence

    def test_both_actual_receipt_bindings_are_required(self):
        export,evidence=self.receipts()
        self.builder.checker_receipts(evidence,export['path'],export['sha256'],'1'*64,'2'*64)
        self.assertEqual(len(self.builder.files),6)

    def test_rehashed_rejected_control_cannot_be_packaged_as_pass(self):
        export,evidence=self.receipts()
        path=evidence['nanoda_receipt']['path']
        value=json.loads((self.root/path).read_text());value['expected_success']=False
        evidence['nanoda_receipt']=self.file(path,json.dumps(value).encode())
        with self.assertRaisesRegex(RuntimeError,'rejected control'):
            self.builder.checker_receipts(evidence,export['path'],export['sha256'],'1'*64,'2'*64)

    def test_rehashed_different_export_is_rejected(self):
        export,evidence=self.receipts()
        path=evidence['paranoid_receipt']['path']
        value=json.loads((self.root/path).read_text());value['export_sha256']='3'*64
        evidence['paranoid_receipt']=self.file(path,json.dumps(value).encode())
        with self.assertRaisesRegex(RuntimeError,'different export'):
            self.builder.checker_receipts(evidence,export['path'],export['sha256'],'1'*64,'2'*64)

    def test_boolean_receipt_schema_version_is_rejected(self):
        export,evidence=self.receipts()
        path=evidence['nanoda_receipt']['path']
        value=json.loads((self.root/path).read_text());value['schema_version']=True
        evidence['nanoda_receipt']=self.file(path,json.dumps(value).encode())
        with self.assertRaisesRegex(RuntimeError,'did not accept'):
            self.builder.checker_receipts(evidence,export['path'],export['sha256'],'1'*64,'2'*64)

    def test_duplicate_json_evidence_key_is_rejected(self):
        entry=self.file('.lake/certification/duplicate.json',b'{"accepted":true,"accepted":true}')
        self.builder.entry(entry)
        with self.assertRaisesRegex(RuntimeError,'duplicate JSON'):
            self.builder.read_json(entry['path'])

    def test_missing_private_module_part_fails_before_packaging(self):
        path='.lake/certification/Helper.olean.private'
        entry=self.file(path,b'private');(self.root/path).unlink()
        with self.assertRaises(OSError): self.builder.entry(entry)

    def test_changed_private_module_part_preserves_previous_archive(self):
        entry=self.file('.lake/certification/Helper.olean.private',b'private')
        self.builder.entry(entry)
        destination=self.root/'evidence.tar.gz';destination.write_bytes(b'previous')
        (self.root/entry['path']).write_bytes(b'changed')
        with self.assertRaisesRegex(RuntimeError,'changed while packaging'):
            self.builder.write(destination,'evidence',{})
        self.assertEqual(destination.read_bytes(),b'previous')

    def test_archive_includes_public_private_and_server_parts(self):
        for suffix in ['.olean','.olean.private','.olean.server']:
            self.builder.entry(self.file('.lake/certification/Helper'+suffix,suffix.encode()))
        destination=self.root/'evidence.tar.gz';self.builder.write(destination,'evidence',{'scope':'test'})
        with tarfile.open(destination,'r:gz') as archive:
            manifest=json.load(archive.extractfile('evidence/EVIDENCE.json'))
            self.assertEqual(manifest['files_sha256'],self.builder.files)
            for name,digest in self.builder.files.items():
                info=archive.getmember('evidence/'+name)
                self.assertEqual((info.uid,info.gid,info.mtime),(0,0,0))
                self.assertEqual(hashlib.sha256(archive.extractfile(info).read()).hexdigest(),digest)

    def test_archive_is_deterministic(self):
        self.builder.entry(self.file('.lake/certification/proof.ndjson',b'proof\n'*1000))
        first=self.root/'first.tar.gz';second=self.root/'second.tar.gz'
        self.builder.write(first,'evidence',{'scope':'test'})
        self.builder.write(second,'evidence',{'scope':'test'})
        self.assertEqual(sha256(first),sha256(second))

    def test_parent_and_symlink_escapes_are_rejected(self):
        for name in ['../secret','.lake/../secret','/secret','.lake//secret','.lake/./secret']:
            with self.subTest(name=name),self.assertRaises(RuntimeError): self.builder.add(name,'0'*64)
        outside=self.file('outside',b'outside')
        (self.root/'.lake/certification/link').symlink_to(self.root.resolve()/'outside')
        with self.assertRaises(OSError): self.builder.add('.lake/certification/link',outside['sha256'])
        (self.root/'.lake/linked').symlink_to((self.root/'.lake/certification').resolve(),target_is_directory=True)
        with self.assertRaises(OSError): self.builder.add('.lake/linked/link',outside['sha256'])

    def test_manifest_name_is_reserved(self):
        with self.assertRaisesRegex(RuntimeError,'reserved'): self.builder.add('EVIDENCE.json','0'*64)

    def test_large_export_is_streamed_with_bounded_memory(self):
        path=self.root/'.lake/certification/large.ndjson'
        with path.open('wb') as stream:
            for _ in range(16): stream.write(b'x'*1024*1024)
        self.builder.add('.lake/certification/large.ndjson',sha256(path))
        tracemalloc.start()
        try:
            self.builder.write(self.root/'large.tar.gz','evidence',{})
            _,peak=tracemalloc.get_traced_memory()
        finally: tracemalloc.stop()
        self.assertLess(peak,6*1024*1024)

    def test_unbounded_stream_reads_are_rejected(self):
        with self.assertRaises(RuntimeError): HashingReader(None).read()


if __name__=='__main__': unittest.main(verbosity=2)
