# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Exercise real memory accounting and guard failure/cleanup paths.

Injected failures are controls, not evidence about an external command or host.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
CONTAINERS = ROOT / 'containers'
sys.path.insert(0, str(CONTAINERS))
from memory_monitor import host_snapshot, owned_tree, process_running


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--label', required=True)
    args = parser.parse_args()
    require(args.label.replace('-', '').replace('_', '').isalnum(), 'Invalid control label')
    base = Path(os.environ.get('PROVENCHANCE_MEMORY_EVIDENCE_DIR', ROOT / '.lake/memory-records'))
    base.mkdir(parents=True, exist_ok=True)
    output = base / (args.label + '.controls.json')
    require(not output.exists(), 'Control receipt already exists')
    started = time.monotonic()
    checks = []
    sources = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
               for path in [Path(__file__).resolve(), CONTAINERS / 'memory_guard.py',
                            CONTAINERS / 'memory_monitor.py']}
    guard = CONTAINERS / 'memory_guard.py'
    fixture = base / (args.label + '.fixture.py')
    with fixture.open('x') as stream:
        stream.write('''# (c) Meta Platforms, Inc. and affiliates.
from pathlib import Path
import json, os, subprocess, sys, time
child = subprocess.Popen([sys.executable, '-c',
    'import time; data=bytearray(48*1024**2); time.sleep(600)'], start_new_session=True)
Path(sys.argv[1]).write_text(json.dumps({'parent': os.getpid(), 'child': child.pid}))
if len(sys.argv) > 2:
    while not Path(sys.argv[2]).exists():
        time.sleep(0.1)
else:
    child.wait()
''')

    def run_case(case, command, expected_stop, started_command, injection=None, limit=128):
        label = args.label + '-' + case
        memory_path = base / (label + '.memory.json')
        require(not memory_path.exists(), 'Case receipt already exists: ' + label)
        arguments = ['--allow-warning', label, str(limit), *command]
        if injection is None:
            invocation = [sys.executable, str(guard), *arguments]
        else:
            bootstrap = '''import runpy, sys
from pathlib import Path
source = Path(sys.argv[1]); sys.path.insert(0, str(source))
import memory_monitor
''' + injection + '''
sys.argv = [str(source/'memory_guard.py'), *sys.argv[2:]]
runpy.run_path(str(source/'memory_guard.py'), run_name='__main__')
'''
            invocation = [sys.executable, '-c', bootstrap, str(CONTAINERS), *arguments]
        result = subprocess.run(invocation, capture_output=True, text=True, timeout=240)
        require(memory_path.exists(), 'Guard omitted receipt: ' + label + '\n' + result.stderr)
        memory = json.loads(memory_path.read_text())
        require(memory['command_started'] is started_command, 'Wrong command-start result: ' + label)
        require(memory['guard_stop'] == expected_stop, 'Wrong stop reason: ' + label + '\n' + str(memory))
        expected_status = 'passed' if expected_stop is None else 'failed'
        require(memory['status'] == expected_status, 'Wrong receipt status: ' + label)
        require((result.returncode == 0) == (expected_stop is None), 'Wrong wrapper exit: ' + label)
        check = {'check': case, 'status': 'passed', 'guard_receipt': memory_path.name,
                 'guard_receipt_sha256': hashlib.sha256(memory_path.read_bytes()).hexdigest(),
                 'expected_guard_stop': expected_stop, 'injected_control': injection is not None}
        task_log = base / (label + '.task.log')
        if task_log.is_file():
            check.update(guard_log=task_log.name,
                         guard_log_sha256=hashlib.sha256(task_log.read_bytes()).hexdigest())
        if 'peak_process_tree_rss_kib' in memory:
            check['peak_process_tree_rss_kib'] = memory['peak_process_tree_rss_kib']
        checks.append(check)
        print('Memory guard control PASS:', case, flush=True)

    actual = host_snapshot()
    require(actual['available_host_percent'] >= 25 and actual.get('macos_pressure_level', 1) in {1, 2},
            'Controls need host reserve and no critical pressure')
    run_case('actual-command', [sys.executable, '-c',
             'import time; data=bytearray(16*1024**2); time.sleep(2)'], None, True)
    run_case('startup-probe', [sys.executable, '-c', 'raise SystemExit(99)'],
             'startup_probe_failed', False,
             "def unavailable():\n    raise RuntimeError('injected startup-probe failure')\nmemory_monitor.host_snapshot = unavailable\n")
    run_case('critical-pressure', [sys.executable, '-c', 'raise SystemExit(99)'],
             'startup_memory_reserve', False,
             "original = memory_monitor.host_snapshot\ndef critical():\n    value = original(); value['macos_pressure_level'] = 4; return value\nmemory_monitor.host_snapshot = critical\n")
    run_case('command-start', [str(base / (args.label + '.missing-command'))],
             'command_start_failed', False)

    for case in ['rss', 'monitor-probe', 'parent-exit']:
        pids = base / (args.label + '-' + case + '.pids.json')
        release = base / (args.label + '-' + case + '.release')
        require(not pids.exists() and not release.exists(), 'Fixture identity already exists')
        command = [sys.executable, str(fixture), str(pids)]
        limit = 64 if case == 'rss' else 128
        injection = None
        expected = 'process_tree_rss_limit'
        if case == 'monitor-probe':
            expected = 'monitor_probe_failed'
            injection = '''original = memory_monitor.owned_tree
observed = 0
def unavailable(root):
    global observed
    owned, rss = original(root)
    if len(owned) > 1:
        observed += 1
    if observed >= 3:
        raise RuntimeError('injected probe failure after observing a detached child')
    return owned, rss
memory_monitor.owned_tree = unavailable
'''
        if case == 'parent-exit':
            expected = 'surviving_owned_process'
            command.append(str(release))
            injection = '''original = memory_monitor.owned_tree
def capture(root):
    owned, rss = original(root)
    if len(owned) > 1:
        Path(''' + repr(str(release)) + ''').touch()
    return owned, rss
memory_monitor.owned_tree = capture
'''
        identities = {}
        try:
            run_case(case, command, expected, True, injection, limit)
            require(pids.exists(), 'Guard stopped before fixture started: ' + case)
            identities = json.loads(pids.read_text())
            deadline = time.monotonic() + 15
            while True:
                alive = []
                for pid in identities.values():
                    if process_running(pid):
                        alive.append(pid)
                if not alive or time.monotonic() >= deadline:
                    break
                time.sleep(0.1)
            require(not alive, 'Guard left observed processes running: ' + str(alive))
            checks[-1]['detached_processes'] = identities
            checks[-1]['surviving_running_processes'] = alive
        finally:
            if not identities and pids.exists():
                identities = json.loads(pids.read_text())
            for pid in identities.values():
                try:
                    if process_running(pid):
                        os.killpg(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

    invalid = subprocess.run([sys.executable, str(guard), '--allow-warning',
        args.label + '-oversized-warning', '129', sys.executable, '-c', 'raise SystemExit(0)'],
        capture_output=True, text=True, timeout=30)
    require(invalid.returncode != 0 and 'at most 128' in invalid.stderr,
            'Warning-pressure ceiling was not enforced')
    checks.append({'check': 'warning-ceiling', 'status': 'passed',
                   'exit_code': invalid.returncode, 'stderr': invalid.stderr})
    require(sources == {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
            'Control sources changed during execution')
    owned, rss = owned_tree(os.getpid())
    receipt = {'status': 'passed', 'checks': checks, 'sources_sha256': sources,
               'elapsed_seconds': time.monotonic()-started, 'final_process_tree_rss_kib': rss,
               'initial_host_pressure': actual,
               'scope': 'Real allocations and observed-descendant cleanup, plus explicitly labeled '
                        'failure injections. These are guard controls, not Lean certification.'}
    with output.open('x') as stream:
        stream.write(json.dumps(receipt, indent=2) + '\n')
    print('Memory guard controls PASS:', len(checks), flush=True)


if __name__ == '__main__':
    main()
