#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Release evidence boundary tests use explicitly synthetic local fixtures."""
import copy
import json
from pathlib import Path
import shutil
import unittest
from unittest.mock import patch

import platform_evidence_tests
import release_evidence as release
from verification import sha256


class ReleaseEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.fixture=platform_evidence_tests.PlatformEvidenceTests(
            'test_complete_bundle_is_bound_to_all_summaries_and_exports')
        self.fixture.setUp()
        self.root=self.fixture.root
        directory,self.entry=self.fixture.package()
        self.directory='docs/platforms/ubuntu-24.04-arm64'
        target=self.root/self.directory
        target.parent.mkdir(parents=True)
        shutil.move(directory,target)
        self.hashes={name:sha256(target/name) for name in release.RECORDS}
        receipt={'schema_version':1,'status':'passed','source_fingerprint':self.fixture.current,
                 'system':'Linux','machine':'aarch64','platform':'SYNTHETIC UNIT PLATFORM',
                 'full_verification':True,'benchmarks':True,'records_sha256':dict(self.hashes),
                 'full_artifact_evidence':self.entry}
        (target/'CONTAINER.json').write_text(json.dumps(receipt))
        self.hashes['CONTAINER.json']=sha256(target/'CONTAINER.json')
        self.container={'schema_version':1,'status':'passed','source_fingerprint':self.fixture.current,
                        'platform':'linux/arm64','network_during_verification':'none',
                        'evidence_directory':self.directory,'records_sha256':self.hashes,
                        'full_artifact_evidence':{**self.entry,'path':self.directory+'/'+self.entry['file_name']}}
        self.patch=patch.object(release,'ROOT',self.root)
        self.patch.start()

    def tearDown(self):
        self.patch.stop();self.fixture.tearDown()

    def test_complete_platform_archive_and_native_container_receipt_are_bound(self):
        source,entry=release.ubuntu_bundle(self.container,self.fixture.current)
        self.assertEqual(source,self.root/self.directory/self.entry['file_name'])
        self.assertEqual(entry,self.entry)

    def test_artifact_archive_cannot_escape_the_platform_directory(self):
        self.container['full_artifact_evidence']['path']='docs/elsewhere.tar.gz'
        with self.assertRaisesRegex(RuntimeError,'escapes'):
            release.ubuntu_bundle(self.container,self.fixture.current)

    def test_changed_container_receipt_is_rejected(self):
        path=self.root/self.directory/'CONTAINER.json'
        record=json.loads(path.read_text());record['machine']='x86_64'
        path.write_text(json.dumps(record));self.hashes['CONTAINER.json']=sha256(path)
        with self.assertRaisesRegex(RuntimeError,'container receipt'):
            release.ubuntu_bundle(self.container,self.fixture.current)

    def test_copy_preserves_the_previous_asset_when_bytes_do_not_match(self):
        source=self.root/self.directory/self.entry['file_name']
        destination=self.root/'dist/asset.tar.gz';destination.parent.mkdir()
        destination.write_bytes(b'previous asset')
        changed={**self.entry,'sha256':'0'*64}
        with self.assertRaisesRegex(RuntimeError,'changed during'):
            release.copy_archive(source,destination,changed)
        self.assertEqual(destination.read_bytes(),b'previous asset')

    def test_streamed_copy_preserves_the_archive_digest(self):
        source=self.root/self.directory/self.entry['file_name']
        destination=self.root/'dist/asset.tar.gz'
        result=release.copy_archive(source,destination,self.entry)
        self.assertEqual(result['sha256'],sha256(destination))
        self.assertEqual(result['file_name'],'asset.tar.gz')

    def test_container_cannot_substitute_another_archive(self):
        path=self.root/self.directory/'CONTAINER.json'
        record=json.loads(path.read_text());record['full_artifact_evidence']['sha256']='0'*64
        path.write_text(json.dumps(record));self.hashes['CONTAINER.json']=sha256(path)
        with self.assertRaisesRegex(RuntimeError,'container receipt'):
            release.ubuntu_bundle(self.container,self.fixture.current)


if __name__=='__main__':unittest.main(verbosity=2)
