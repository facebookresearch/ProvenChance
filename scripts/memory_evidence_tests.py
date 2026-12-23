# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Synthetic receipt-validation controls; never evidence of an actual run."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from evidence import EvidenceBuilder
from memory_evidence import collect, INJECTED, SOURCES, STARTED, STOPS


class MemoryEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory(prefix='memory-evidence-tests-', dir='.lake')
        self.root = Path(self.directory.name)
        self.path = '.lake/memory-records/synthetic.controls.json'
        sources = {}
        for name in SOURCES:
            sources[name] = self.file(name, b'SYNTHETIC SOURCE IDENTITY; NOT EXECUTED\n')
        self.fingerprint = {'sha256': '4'*64, 'files': sources}
        checks = []
        for label, stopped in STOPS.items():
            receipt = {'status': 'passed' if stopped is None else 'failed',
                       'guard_stop': stopped, 'command_started': label in STARTED,
                       'exit_code': (0 if stopped is None else -15) if label in STARTED else None}
            name = 'synthetic-' + label + '.memory.json'
            digest = self.file('.lake/memory-records/' + name, receipt)
            case = {'check': label, 'status': 'passed', 'guard_receipt': name,
                    'guard_receipt_sha256': digest, 'expected_guard_stop': stopped,
                    'injected_control': label in INJECTED}
            if label in {'rss', 'monitor-probe', 'parent-exit'}:
                case.update(detached_processes={'parent': 41, 'child': 42},
                            surviving_running_processes=[])
            checks.append(case)
        checks.append({'check': 'warning-ceiling', 'status': 'passed',
                       'exit_code': 2, 'stderr': 'Synthetic diagnostic: at most 128 MiB'})
        self.record = {'status': 'passed', 'sources_sha256': sources, 'checks': checks}
        self.file(self.path, self.record)

    def tearDown(self):
        self.directory.cleanup()

    def file(self, name, value):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        contents = value if isinstance(value, bytes) else json.dumps(value).encode()
        path.write_bytes(contents)
        return hashlib.sha256(contents).hexdigest()

    def capture(self):
        self.file(self.path, self.record)
        return collect(EvidenceBuilder(self.root), self.path, self.fingerprint)

    def case(self, label):
        return next(case for case in self.record['checks'] if case['check'] == label)

    def alter_receipt(self, label, **changes):
        case = self.case(label)
        path = '.lake/memory-records/' + case['guard_receipt']
        value = json.loads((self.root/path).read_text())
        value.update(changes)
        case['guard_receipt_sha256'] = self.file(path, value)

    def test_complete_control_binds_all_seven_guard_receipts(self):
        manifest = self.capture()
        self.assertEqual(manifest['case_count'], 8)
        self.assertEqual(len(manifest['artifacts_sha256']), 8)
        self.assertEqual(manifest['sources_sha256'], self.fingerprint['files'])

    def test_expected_negative_receipts_keep_failed_status(self):
        manifest = self.capture()
        for label in STOPS:
            case = self.case(label)
            path = '.lake/memory-records/' + case['guard_receipt']
            self.assertIn(path, manifest['artifacts_sha256'])
            value = json.loads((self.root/path).read_text())
            self.assertEqual(value['status'], 'passed' if label == 'actual-command' else 'failed')

    def test_stale_monitor_source_is_rejected(self):
        self.fingerprint = copy.deepcopy(self.fingerprint)
        self.fingerprint['files'][SOURCES[0]] = '9'*64
        with self.assertRaisesRegex(RuntimeError, 'sources differ'):
            self.capture()

    def test_changed_receipt_bytes_are_rejected(self):
        case = self.case('rss')
        self.file('.lake/memory-records/' + case['guard_receipt'], {'substituted': True})
        with self.assertRaisesRegex(RuntimeError, 'evidence changed'):
            self.capture()

    def test_rehashed_oom_cannot_masquerade_as_rss_control(self):
        self.alter_receipt('rss', guard_stop='cgroup_oom_event')
        with self.assertRaisesRegex(RuntimeError, 'outcome differs'):
            self.capture()

    def test_surviving_detached_child_is_rejected(self):
        self.case('parent-exit')['surviving_running_processes'] = [42]
        with self.assertRaisesRegex(RuntimeError, 'left a detached process'):
            self.capture()

    def test_rehashed_success_cannot_replace_an_injected_failure(self):
        self.alter_receipt('monitor-probe', status='passed', guard_stop=None, exit_code=0)
        with self.assertRaisesRegex(RuntimeError, 'outcome differs'):
            self.capture()

    def test_boolean_exit_code_is_rejected(self):
        self.alter_receipt('actual-command', exit_code=False)
        with self.assertRaisesRegex(RuntimeError, 'command exit differs'):
            self.capture()

    def test_failed_guard_can_record_a_clean_parent_exit(self):
        self.alter_receipt('rss', exit_code=0)
        manifest = self.capture()
        path = '.lake/memory-records/' + self.case('rss')['guard_receipt']
        self.assertIn(path, manifest['artifacts_sha256'])
        self.assertEqual(json.loads((self.root/path).read_text())['status'], 'failed')

    def test_duplicate_control_cannot_hide_missing_case(self):
        self.record['checks'][-1] = copy.deepcopy(self.record['checks'][0])
        with self.assertRaisesRegex(RuntimeError, 'missing or duplicated'):
            self.capture()

    def test_missing_case_is_rejected(self):
        self.record['checks'].pop()
        with self.assertRaisesRegex(RuntimeError, 'all eight'):
            self.capture()

    def test_successful_cli_cannot_certify_warning_ceiling(self):
        self.case('warning-ceiling')['exit_code'] = 0
        with self.assertRaisesRegex(RuntimeError, 'ceiling rejection'):
            self.capture()

    def test_receipt_path_cannot_escape_control_directory(self):
        self.case('rss')['guard_receipt'] = '../synthetic-rss.memory.json'
        with self.assertRaises(RuntimeError):
            self.capture()


if __name__ == '__main__':
    unittest.main(verbosity=2)
