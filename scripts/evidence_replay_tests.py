#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import tracemalloc
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
from evidence import EvidenceBuilder
from evidence_replay import extract_verified,inspect_archive,checked_json
from verification import sha256


class ReplayArchiveTests(unittest.TestCase):
    def setUp(self):
        self.temporary=tempfile.TemporaryDirectory(prefix='replay-archive-tests-',dir='.lake')
        self.root=Path(self.temporary.name);self.source=self.root/'source';self.source.mkdir()
        self.destination=self.root/'extracted';self.destination.mkdir()
        self.archive=self.root/'evidence.tar.gz'

    def tearDown(self):self.temporary.cleanup()

    def archive_entries(self,entries):
        with tarfile.open(self.archive,'w:gz') as archive:
            for name,contents,kind in entries:
                member=tarfile.TarInfo(name);member.size=len(contents);member.type=kind
                archive.addfile(member,io.BytesIO(contents) if kind==tarfile.REGTYPE else None)
        return sha256(self.archive)

    def manifest(self,files):
        return json.dumps({'schema_version':1,'metadata':{},'files_sha256':files}).encode()

    def normal_archive(self):
        path=self.source/'Helper.olean.private';path.write_bytes(b'checked-private-part')
        builder=EvidenceBuilder(self.source);builder.add(path.name,sha256(path))
        result=builder.write(self.archive,'evidence',{'scope':'unit-fixture'})
        return result['sha256']

    def test_extracts_every_hashed_artifact(self):
        digest=self.normal_archive()
        manifest=extract_verified(self.archive,digest,self.destination)
        self.assertEqual((self.destination/'Helper.olean.private').read_bytes(),b'checked-private-part')
        self.assertEqual(len(manifest['files_sha256']),1)

    def test_wrong_published_digest_rejected_before_extraction(self):
        self.normal_archive()
        with self.assertRaisesRegex(RuntimeError,'requested digest'):
            extract_verified(self.archive,'0'*64,self.destination)
        self.assertEqual(list(self.destination.iterdir()),[])

    def test_rehashed_archive_with_changed_private_artifact_is_rejected(self):
        original=b'checked-private-part'
        import hashlib
        digest=self.archive_entries([
          ('evidence/Helper.olean.private',b'forged-private-part',tarfile.REGTYPE),
          ('evidence/EVIDENCE.json',self.manifest({'Helper.olean.private':hashlib.sha256(original).hexdigest()}),tarfile.REGTYPE)])
        with self.assertRaisesRegex(RuntimeError,'artifact hash mismatch'):
            extract_verified(self.archive,digest,self.destination)

    def test_archive_symlink_is_rejected(self):
        digest=self.archive_entries([('evidence/proof.ndjson',b'',tarfile.SYMTYPE)])
        with self.assertRaisesRegex(RuntimeError,'special member'):inspect_archive(self.archive,digest)

    def test_parent_traversal_rejected(self):
        digest=self.archive_entries([('evidence/../outside',b'escape',tarfile.REGTYPE)])
        with self.assertRaisesRegex(RuntimeError,'noncanonical'):inspect_archive(self.archive,digest)
        self.assertFalse((self.root/'outside').exists())

    def test_duplicate_archive_member_rejected(self):
        digest=self.archive_entries([('evidence/proof',b'first',tarfile.REGTYPE),
                                     ('evidence/proof',b'second',tarfile.REGTYPE)])
        with self.assertRaisesRegex(RuntimeError,'duplicate'):inspect_archive(self.archive,digest)

    def test_unlisted_archive_artifact_rejected(self):
        digest=self.archive_entries([('evidence/unlisted',b'data',tarfile.REGTYPE),
          ('evidence/EVIDENCE.json',self.manifest({'other':'1'*64}),tarfile.REGTYPE)])
        with self.assertRaisesRegex(RuntimeError,'artifacts differ'):inspect_archive(self.archive,digest)

    def test_missing_listed_archive_artifact_rejected(self):
        digest=self.archive_entries([('evidence/EVIDENCE.json',self.manifest({'missing':'1'*64}),tarfile.REGTYPE)])
        with self.assertRaisesRegex(RuntimeError,'artifacts differ'):inspect_archive(self.archive,digest)

    def test_multiple_archive_roots_rejected(self):
        digest=self.archive_entries([('evidence/proof',b'data',tarfile.REGTYPE),
                                     ('other/EVIDENCE.json',self.manifest({}),tarfile.REGTYPE)])
        with self.assertRaisesRegex(RuntimeError,'multiple evidence'):inspect_archive(self.archive,digest)

    def test_duplicate_json_key_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError,'duplicate JSON'):
            checked_json(b'{"schema_version":1,"schema_version":1}')

    def test_boolean_schema_version_rejected(self):
        manifest={'schema_version':True,'metadata':{},'files_sha256':{'proof':'1'*64}}
        digest=self.archive_entries([('evidence/proof',b'data',tarfile.REGTYPE),
                                     ('evidence/EVIDENCE.json',json.dumps(manifest).encode(),tarfile.REGTYPE)])
        with self.assertRaisesRegex(RuntimeError,'unsupported'):inspect_archive(self.archive,digest)

    def test_nonempty_extraction_destination_rejected(self):
        digest=self.normal_archive();(self.destination/'original').write_bytes(b'preserve')
        with self.assertRaisesRegex(RuntimeError,'empty private'):
            extract_verified(self.archive,digest,self.destination)
        self.assertEqual((self.destination/'original').read_bytes(),b'preserve')

    def test_rehashed_corrupted_gzip_footer_is_rejected(self):
        self.normal_archive()
        contents=bytearray(self.archive.read_bytes());contents[-8]^=1
        self.archive.write_bytes(contents)
        with self.assertRaises(OSError):inspect_archive(self.archive,sha256(self.archive))

    def test_data_hidden_after_tar_end_markers_is_rejected(self):
        import gzip
        self.normal_archive()
        contents=gzip.decompress(self.archive.read_bytes())
        self.archive.write_bytes(gzip.compress(contents+b'hidden-payload'))
        with self.assertRaisesRegex(RuntimeError,'unexpected data after'):
            inspect_archive(self.archive,sha256(self.archive))

    def test_large_export_extraction_uses_bounded_memory(self):
        path=self.source/'large.ndjson'
        with path.open('wb') as output:
            for _ in range(16):output.write(b'x'*1024*1024)
        builder=EvidenceBuilder(self.source);builder.add(path.name,sha256(path))
        digest=builder.write(self.archive,'evidence',{})['sha256']
        tracemalloc.start()
        try:
            extract_verified(self.archive,digest,self.destination)
            _,peak=tracemalloc.get_traced_memory()
        finally:tracemalloc.stop()
        self.assertLess(peak,8*1024*1024)
        self.assertEqual(sha256(path),sha256(self.destination/path.name))


if __name__=='__main__':unittest.main(verbosity=2)
