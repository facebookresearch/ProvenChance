# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Validate and collect the actual memory-guard control receipts."""
from pathlib import PurePosixPath

from evidence import relative_name
from verification import require


SOURCES = ('scripts/memory_guard_tests.py', 'containers/memory_guard.py',
           'containers/memory_monitor.py')
STOPS = {'actual-command': None, 'startup-probe': 'startup_probe_failed',
         'critical-pressure': 'startup_memory_reserve', 'command-start': 'command_start_failed',
         'rss': 'process_tree_rss_limit', 'monitor-probe': 'monitor_probe_failed',
         'parent-exit': 'surviving_owned_process'}
INJECTED = {'startup-probe', 'critical-pressure', 'monitor-probe', 'parent-exit'}
STARTED = {'actual-command', 'rss', 'monitor-probe', 'parent-exit'}


def collect(builder, path: str, fingerprint: dict) -> dict:
    """Check the control outcomes and bind all referenced receipt bytes.

    Expected failures remain failed guard receipts. They establish successful
    negative controls, not successful Lean or application executions.
    """
    name = relative_name(path)
    require(name.suffix == '.json', 'memory control record must be JSON')
    digest = builder.hash(path)
    builder.add(path, digest)
    record = builder.read_json(path)
    require(isinstance(record, dict), 'invalid memory control record')
    expected_sources = {source: fingerprint['files'].get(source) for source in SOURCES}
    require(all(isinstance(value, str) for value in expected_sources.values()) and
            record.get('sources_sha256') == expected_sources,
            'memory control sources differ from the validated snapshot')
    checks = record.get('checks')
    require(record.get('status') == 'passed' and isinstance(checks, list) and len(checks) == 8,
            'memory controls did not complete all eight cases')
    require(all(isinstance(case, dict) for case in checks), 'invalid memory control case')
    names = [case.get('check') for case in checks]
    require(all(isinstance(label, str) for label in names) and
            len(set(names)) == 8 and set(names) == {*STOPS, 'warning-ceiling'},
            'memory control coverage is missing or duplicated')
    artifacts = {path: digest}

    def sibling(file_name, expected_digest):
        relative = relative_name(file_name)
        require(len(relative.parts) == 1, 'memory receipt escapes its control directory')
        target = str(PurePosixPath(name.parent) / relative)
        builder.add(target, expected_digest)
        artifacts[target] = expected_digest
        return target

    for case in checks:
        label = case['check']
        require(case.get('status') == 'passed', 'memory control case failed: ' + label)
        if label == 'warning-ceiling':
            require(type(case.get('exit_code')) is int and case['exit_code'] != 0 and
                    isinstance(case.get('stderr'), str) and 'at most 128' in case['stderr'],
                    'warning-pressure ceiling rejection is missing')
            continue
        require(case.get('expected_guard_stop') == STOPS[label] and
                case.get('injected_control') is (label in INJECTED),
                'memory control experiment differs: ' + label)
        require(isinstance(case.get('guard_receipt'), str) and
                isinstance(case.get('guard_receipt_sha256'), str),
                'memory guard receipt binding is missing: ' + label)
        target = sibling(case['guard_receipt'], case['guard_receipt_sha256'])
        guarded = builder.read_json(target)
        require(isinstance(guarded, dict), 'invalid memory guard receipt: ' + label)
        expected_status = 'passed' if STOPS[label] is None else 'failed'
        require(guarded.get('status') == expected_status and
                guarded.get('guard_stop') == STOPS[label] and
                guarded.get('command_started') is (label in STARTED),
                'memory guard outcome differs: ' + label)
        if label in STARTED:
            code = guarded.get('exit_code')
            # A parent may exit cleanly after its descendant is terminated.
            # The guard stop still makes that run fail.
            require(type(code) is int and (STOPS[label] is not None or code == 0),
                    'memory guard command exit differs: ' + label)
        if label in {'rss', 'monitor-probe', 'parent-exit'}:
            identities = case.get('detached_processes')
            require(isinstance(identities, dict) and set(identities) == {'parent', 'child'} and
                    all(type(pid) is int and pid > 0 for pid in identities.values()) and
                    case.get('surviving_running_processes') == [],
                    'memory control left a detached process running: ' + label)
        if 'guard_log' in case:
            sibling(case['guard_log'], case['guard_log_sha256'])
    return {'path': path, 'sha256': digest, 'case_count': 8,
            'sources_sha256': expected_sources, 'artifacts_sha256': artifacts}
