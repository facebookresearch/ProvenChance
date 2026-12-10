#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Input-stability guard tests; synthetic files are not native certificates."""
from pathlib import Path
import json
import tempfile
import unittest
from unittest.mock import patch

import execution
from verification import sha256


class NativeCaptureTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory(prefix="native-capture-tests-", dir=".lake")
        self.root = Path(self.directory.name).resolve()
        self.work = self.root / ".lake/certification"
        self.work.mkdir(parents=True)
        binaries = self.root / ".lake/build/bin"
        binaries.mkdir(parents=True)
        for name in ["provenchance", "stochastic_export"]:
            (binaries / name).write_bytes(b"SYNTHETIC UNIT FILE: " + name.encode())
        self.external = self.root / "external data"
        self.external.mkdir()
        self.input = self.external / "observations with spaces.txt"
        self.input.write_bytes(b"# exact input bytes\n1.25\n-0\n")
        self.trace = self.work / "sample.trace.json"
        self.trace.write_bytes(b'{"scope":"synthetic unit metadata"}\n')
        self.trace_digest = sha256(self.trace)
        self.fingerprint = {"sha256": "1" * 64, "files": {}}
        self.patchers = [patch.object(execution, "ROOT", self.root),
                         patch.object(execution, "WORK", self.work),
                         patch.object(execution, "source_fingerprint", return_value=self.fingerprint)]
        for item in self.patchers:
            item.start()

    def tearDown(self):
        for item in reversed(self.patchers):
            item.stop()
        self.directory.cleanup()

    def capture(self):
        return execution.capture_native_inputs("sample", input_path=self.input,
                                               executables=("provenchance", "stochastic_export"))

    def check(self, captured):
        execution.check_native_inputs(captured, self.trace, self.trace_digest, input_path=self.input)

    def test_external_filename_is_preserved_in_a_canonical_snapshot(self):
        captured = self.capture()
        snapshot = self.root / captured["input_path"]
        self.assertEqual(snapshot.read_bytes(), self.input.read_bytes())
        self.assertEqual(captured["input_sha256"], sha256(self.input))
        self.check(captured)

    def test_changed_source_is_rejected(self):
        captured = self.capture()
        with patch.object(execution, "source_fingerprint", return_value={"sha256": "2" * 64, "files": {}}):
            with self.assertRaisesRegex(RuntimeError, "source changed"):
                self.check(captured)

    def test_changed_exporter_is_rejected(self):
        captured = self.capture()
        (self.root / ".lake/build/bin/stochastic_export").write_bytes(b"substituted exporter")
        with self.assertRaisesRegex(RuntimeError, "executable changed"):
            self.check(captured)

    def test_changed_trace_is_rejected(self):
        captured = self.capture()
        self.trace.write_bytes(b"substituted trace")
        with self.assertRaisesRegex(RuntimeError, "trace changed"):
            self.check(captured)

    def test_changed_original_data_is_rejected(self):
        captured = self.capture()
        self.input.write_bytes(b"substituted input")
        with self.assertRaisesRegex(RuntimeError, "input changed"):
            self.check(captured)

    def test_changed_archived_data_is_rejected(self):
        captured = self.capture()
        (self.root / captured["input_path"]).write_bytes(b"substituted archive")
        with self.assertRaisesRegex(RuntimeError, "input changed"):
            self.check(captured)

    def test_symlink_input_is_rejected(self):
        link = self.external / "symlink.txt"
        link.symlink_to(self.input)
        with self.assertRaises(OSError):
            execution.capture_native_inputs("sample", input_path=link)

    def test_input_changed_during_copy_preserves_previous_snapshot(self):
        destination = self.work / "sample.input.txt"
        destination.write_bytes(b"previous snapshot")
        original_copy = execution.shutil.copyfileobj

        def changed_copy(source, output, *, length):
            original_copy(source, output, length=length)
            self.input.write_bytes(b"changed during copying")

        with patch.object(execution.shutil, "copyfileobj", side_effect=changed_copy):
            with self.assertRaisesRegex(RuntimeError, "input changed while capturing"):
                self.capture()
        self.assertEqual(destination.read_bytes(), b"previous snapshot")
        self.assertEqual(list(self.work.glob("sample.input-*")), [])

    def synthetic_record(self):
        return {"label": "sample", "nanoda": "passed", "lean_kernel": "passed",
                "source_fingerprint": self.fingerprint, "native_executable_sha256": "3" * 64,
                "scope": "SYNTHETIC UNIT METADATA; NOT CERTIFICATION EVIDENCE"}

    def test_native_record_symlink_cannot_overwrite_external_data(self):
        (self.work / "sample.record.json").symlink_to(self.input)
        original = self.input.read_bytes()
        with self.assertRaisesRegex(RuntimeError, "record must not be a symlink"):
            execution.write_native_record(self.synthetic_record())
        self.assertEqual(self.input.read_bytes(), original)

    def test_failed_record_write_preserves_previous_metadata(self):
        destination = self.work / "sample.record.json"
        destination.write_bytes(b"previous native record")

        def failed_dump(record, stream, **kwargs):
            stream.write("incomplete record")
            raise OSError("simulated write failure")

        with patch.object(execution.json, "dump", side_effect=failed_dump):
            with self.assertRaisesRegex(OSError, "simulated write failure"):
                execution.write_native_record(self.synthetic_record())
        self.assertEqual(destination.read_bytes(), b"previous native record")
        self.assertEqual(list(self.work.glob("sample.record-*")), [])

    def test_native_record_matches_the_returned_metadata(self):
        record = self.synthetic_record()
        self.assertIs(execution.write_native_record(record), record)
        self.assertEqual(json.loads((self.work / "sample.record.json").read_text()), record)


if __name__ == "__main__":
    unittest.main(verbosity=2)
