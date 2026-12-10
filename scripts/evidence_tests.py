#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Run all archive, replay, source-binding and platform evidence guard tests."""
import sys
import unittest
import evidence_builder_tests
import evidence_replay_tests
import evidence_collect_tests
import platform_evidence_tests
import release_archive_tests
import release_evidence_tests
import native_capture_tests

if __name__=='__main__':
    suite=unittest.TestSuite(unittest.defaultTestLoader.loadTestsFromModule(module) for module in
        [evidence_builder_tests,evidence_replay_tests,evidence_collect_tests,platform_evidence_tests,
         release_archive_tests,release_evidence_tests,native_capture_tests])
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
