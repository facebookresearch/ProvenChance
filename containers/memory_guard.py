# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
from pathlib import Path
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time

source_directory = Path(__file__).resolve().parent
base = Path(os.environ.get('PROVENCHANCE_MEMORY_EVIDENCE_DIR',
    str(source_directory.parent / '.lake/memory-records')))
import argparse
parser = argparse.ArgumentParser(description='Run a command with a sampled process-tree RSS ceiling and a host memory reserve.')
parser.add_argument('--allow-warning', action='store_true',
    help='Allow macOS warning pressure for commands limited to at most 128 MiB')
parser.add_argument('label', help='Unique receipt label, using letters, digits, underscores or hyphens')
parser.add_argument('rss_limit_mib', type=int, help='Positive process-tree RSS ceiling in MiB')
parser.add_argument('command', nargs=argparse.REMAINDER)
args = parser.parse_args()
label, limit, command = args.label, args.rss_limit_mib * 1024, args.command
if not re.fullmatch(r'[A-Za-z0-9_-]+', label) or not command or limit <= 0:
    parser.error('A valid unique label, a positive RSS limit and a command are required')
if args.allow_warning and args.rss_limit_mib > 128:
    parser.error('--allow-warning requires an RSS ceiling of at most 128 MiB')
try:
    reserve_percentage = int(os.environ.get('PROVENCHANCE_HOST_RESERVE_PERCENT', '25'))
except ValueError:
    parser.error('PROVENCHANCE_HOST_RESERVE_PERCENT must be an integer')
if not 15 <= reserve_percentage <= 90:
    parser.error('PROVENCHANCE_HOST_RESERVE_PERCENT must be in 15..90')
base.mkdir(parents=True, exist_ok=True)
log_path = base / (label + '.task.log')
record_path = base / (label + '.memory.json')
if log_path.exists() or record_path.exists():
    parser.error('The receipt label already exists; choose a new label')

def host_pressure():
    return host_snapshot()

def process_tree(pid):
    return owned_tree(pid)

def tree_rss(pid):
    global last_owned
    owned, rss = process_tree(pid)
    last_owned.update(owned)
    return rss, len(owned)

def acceptable_pressure(snapshot):
    return snapshot.get('macos_pressure_level', 1) in ({1, 2} if args.allow_warning else {1})

def new_oom_events(snapshot, initial):
    previous = {item['path']: item['events'] for item in initial.get('effective_cgroup_limits', [])}
    return any(item['events'].get(key, 0) > previous.get(item['path'], {}).get(key, 0)
               for item in snapshot.get('effective_cgroup_limits', [])
               for key in ['oom', 'oom_kill'])

try:
    from memory_monitor import host_snapshot, owned_tree, process_running
    initial_pressure = host_pressure()
    minimum_free = initial_pressure['available_host_percent']
except Exception as error:
    record_path.write_text(json.dumps({'status': 'failed', 'command': command,
        'command_started': False, 'guard_stop': 'startup_probe_failed',
        'monitor_error': repr(error)}, indent=2) + '\n')
    log_path.write_text('Memory guard startup probe failed: ' + repr(error) + '\n')
    raise SystemExit(1)
if minimum_free < reserve_percentage or not acceptable_pressure(initial_pressure):
    reason = 'Memory guard refused startup: inadequate host reserve or non-normal system pressure'
    record_path.write_text(json.dumps({'status': 'failed', 'command': command,
        'command_started': False, 'guard_stop': 'startup_memory_reserve',
        'initial_host_pressure': initial_pressure}, indent=2) + '\n')
    log_path.write_text(reason + '\n')
    raise SystemExit(reason)
started = time.monotonic()
peak = 0
samples = []
stopped = None
monitor_error = None
termination_errors = []
monitor_sources = {name: hashlib.sha256((source_directory/name).read_bytes()).hexdigest()
                   for name in ['memory_guard.py', 'memory_monitor.py']}
with log_path.open('x') as output:
    try:
        process = subprocess.Popen(command, stdout=output, stderr=subprocess.STDOUT,
            start_new_session=True, env=dict(os.environ, LEAN_NUM_THREADS='2'))
    except Exception as error:
        record_path.write_text(json.dumps({'status': 'failed', 'command': command,
            'command_started': False, 'guard_stop': 'command_start_failed',
            'command_error': repr(error), 'initial_host_pressure': initial_pressure,
            'monitor_sources_sha256': monitor_sources}, indent=2) + '\n')
        raise SystemExit(1)
    last_owned = {process.pid}
    def terminate(signum=None, frame=None):
        global stopped
        if signum is not None and stopped is None:
            stopped = 'guard_interrupted'
        if last_owned:
            owned = set(last_owned) | {process.pid}
            try:
                owned.update(process_tree(process.pid)[0])
            except Exception as error:
                termination_errors.append(repr(error))
            groups = {}
            for pid in owned:
                try:
                    if not process_running(pid):
                        continue
                    group = os.getpgid(pid)
                except ProcessLookupError:
                    continue
                if group in owned:
                    groups.setdefault(group, set()).add(pid)
            if groups and process.poll() is not None and stopped is None:
                stopped = 'surviving_owned_process'
            for group in groups:
                try:
                    os.killpg(group, signal.SIGTERM)
                except ProcessLookupError:
                    pass
            deadline = time.monotonic() + 5
            while time.monotonic() < deadline:
                process.poll()
                alive = False
                for group, members in groups.items():
                    for pid in members:
                        try:
                            alive |= process_running(pid) and os.getpgid(pid) == group
                        except ProcessLookupError:
                            pass
                if not alive:
                    break
                time.sleep(0.1)
            for group, members in groups.items():
                live_member = False
                for pid in members:
                    try:
                        live_member |= process_running(pid) and os.getpgid(pid) == group
                    except ProcessLookupError:
                        pass
                if live_member:
                    try:
                        os.killpg(group, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
            process.wait()
    signal.signal(signal.SIGTERM, terminate)
    signal.signal(signal.SIGINT, terminate)
    available, pressure = minimum_free, initial_pressure
    next_pressure = next_report = time.monotonic()
    try:
        while process.poll() is None:
            current, count = tree_rss(process.pid)
            peak = max(peak, current)
            now = time.monotonic()
            if now >= next_pressure:
                pressure = host_pressure()
                available = pressure['available_host_percent']
                minimum_free = min(minimum_free, available)
                next_pressure = now + 2
            samples.append({'seconds': round(now-started, 3), 'rss_kib': current,
                'processes': count, 'available_host_percent': available, **pressure})
            new_oom = new_oom_events(pressure, initial_pressure)
            if current > limit or available < reserve_percentage or not acceptable_pressure(pressure) or new_oom:
                stopped = ('cgroup_oom_event' if new_oom else
                           'process_tree_rss_limit' if current > limit else
                           'host_memory_reserve' if available < reserve_percentage else
                           'host_memory_pressure')
                terminate()
                break
            if now >= next_report:
                print(label, 'RSS MiB', round(current/1024, 1),
                    'peak', round(peak/1024, 1), 'host available %', available, flush=True)
                next_report = now + 45
            time.sleep(1)
        code = process.wait()
    except Exception as error:
        stopped = stopped or 'monitor_probe_failed'
        monitor_error = repr(error)
        print(label, 'monitor probe failed:', monitor_error, flush=True)
        terminate()
        code = process.wait()
    finally:
        terminate()
final_pressure = None
try:
    final_pressure = host_pressure()
    if new_oom_events(final_pressure, initial_pressure):
        stopped = 'cgroup_oom_event'
except Exception as error:
    stopped = stopped or 'final_monitor_probe_failed'
    monitor_error = monitor_error or repr(error)
if termination_errors and stopped is None:
    stopped = 'cleanup_probe_failed'
receipt = {'status': 'passed' if code == 0 and stopped is None else 'failed',
    'command': command, 'exit_code': code, 'guard_stop': stopped,
    'rss_limit_kib': limit, 'peak_process_tree_rss_kib': peak,
    'minimum_available_host_percent': minimum_free, 'minimum_reserve_percent': reserve_percentage,
    'allow_warning_pressure': args.allow_warning,
    'initial_host_pressure': initial_pressure,
    'final_host_pressure': final_pressure,
    'monitor_sources_sha256': monitor_sources, 'monitor_error': monitor_error,
    'termination_errors': termination_errors, 'command_started': True,
    'sampling_seconds': 1, 'elapsed_seconds': time.monotonic()-started, 'samples': samples,
    'scope': 'Sampled process-tree RSS ceiling and host reserve; macOS uses direct kernel/libproc queries. Cleanup covers observed descendants. A guard stop or monitoring error is a failed task, never a successful check.'}
record_path.write_text(json.dumps(receipt, indent=2) + '\n')
print(label, receipt['status'].upper(), 'exit', code, 'peak MiB', round(peak/1024,1), flush=True)
raise SystemExit(code if code != 0 else (1 if stopped else 0))
