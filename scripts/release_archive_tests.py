#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Source archive integrity and resource tests use temporary local fixtures."""
import hashlib
import json
from pathlib import Path
import tarfile
import tempfile
import tracemalloc
import unittest

from release_archive import write_source_archive
from verification import sha256


class SourceArchiveTests(unittest.TestCase):
    def setUp(self):
        self.directory=tempfile.TemporaryDirectory(prefix='source-archive-tests-',dir='.lake')
        self.root=Path(self.directory.name);self.hashes={}

    def tearDown(self):self.directory.cleanup()

    def file(self,name,data):
        path=self.root/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
        self.hashes[name]=sha256(path)

    def package(self,name='release.tar.gz'):
        return write_source_archive(self.root,self.root/name,'release',self.hashes,
                                    {'files_sha256':self.hashes,'scope':'temporary test files'})

    def test_source_manifest_and_all_file_bytes_are_bound(self):
        self.file('library/Proof.lean',b'example : True := True.intro\n')
        result=self.package()
        with tarfile.open(self.root/result['file_name'],'r:gz') as archive:
            manifest=json.load(archive.extractfile('release/RELEASE.json'))
            self.assertEqual(manifest['files_sha256'],self.hashes)
            for name,digest in self.hashes.items():
                self.assertEqual(hashlib.sha256(archive.extractfile('release/'+name).read()).hexdigest(),digest)

    def test_nanoda_binary_mode_and_deterministic_metadata_are_preserved(self):
        self.file('tools/nanoda/Test/nanoda_bin',b'temporary test bytes, not an executable')
        self.file('scripts/check.py',b'temporary test bytes')
        self.package()
        with tarfile.open(self.root/'release.tar.gz','r:gz') as archive:
            self.assertEqual(archive.getmember('release/tools/nanoda/Test/nanoda_bin').mode,0o755)
            self.assertEqual(archive.getmember('release/scripts/check.py').mode,0o644)
            for member in archive:self.assertEqual((member.uid,member.gid,member.mtime),(0,0,0))

    def test_same_source_produces_identical_archive(self):
        self.file('README.md',b'temporary source fixture\n')
        first=self.package('one.tar.gz');second=self.package('two.tar.gz')
        self.assertEqual(first['sha256'],second['sha256'])

    def test_changed_source_preserves_the_previous_archive(self):
        self.file('README.md',b'original');(self.root/'README.md').write_bytes(b'changed')
        (self.root/'release.tar.gz').write_bytes(b'previous archive')
        with self.assertRaisesRegex(RuntimeError,'source changed'):self.package()
        self.assertEqual((self.root/'release.tar.gz').read_bytes(),b'previous archive')

    def test_source_symlink_is_rejected(self):
        self.file('README.md',b'original');path=self.root/'README.md';path.unlink()
        other=self.root/'other';other.write_bytes(b'original');path.symlink_to(other.resolve())
        with self.assertRaises(OSError):self.package()

    def test_large_source_is_streamed_with_bounded_memory(self):
        self.file('docs/large.md',b'x'*16*1024*1024)
        tracemalloc.start()
        try:
            self.package();_,peak=tracemalloc.get_traced_memory()
        finally:tracemalloc.stop()
        self.assertLess(peak,6*1024*1024)


if __name__=='__main__':unittest.main(verbosity=2)
