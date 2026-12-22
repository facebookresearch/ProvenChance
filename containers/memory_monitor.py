# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
import ctypes
import errno
import os
from pathlib import Path
import sys


class TaskInfo(ctypes.Structure):
    _fields_ = [(name, ctypes.c_uint64) for name in
        ['virtual_size', 'resident_size', 'total_user', 'total_system',
         'threads_user', 'threads_system']] + [(name, ctypes.c_int32) for name in
        ['policy', 'faults', 'pageins', 'cow_faults', 'messages_sent', 'messages_received',
         'syscalls_mach', 'syscalls_unix', 'csw', 'threadnum', 'numrunning', 'priority']]


class SwapUsage(ctypes.Structure):
    _fields_ = [('total', ctypes.c_uint64), ('available', ctypes.c_uint64),
               ('used', ctypes.c_uint64), ('page_size', ctypes.c_uint32),
               ('encrypted', ctypes.c_uint32)]


if sys.platform == 'darwin':
    if ctypes.sizeof(TaskInfo) != 96 or ctypes.sizeof(SwapUsage) != 32:
        raise RuntimeError('Unexpected macOS memory-monitor ABI sizes')
    system = ctypes.CDLL(None, use_errno=True)
    system.memorystatus_get_level.argtypes = [ctypes.POINTER(ctypes.c_int)]
    system.memorystatus_get_level.restype = ctypes.c_int
    system.sysctlbyname.argtypes = [ctypes.c_char_p, ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_size_t), ctypes.c_void_p, ctypes.c_size_t]
    system.sysctlbyname.restype = ctypes.c_int
    proc = ctypes.CDLL('/usr/lib/libproc.dylib', use_errno=True)
    proc.proc_listpids.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_int]
    proc.proc_listpids.restype = ctypes.c_int
    proc.proc_pidinfo.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_int]
    proc.proc_pidinfo.restype = ctypes.c_int


def checked_sysctl(name, value):
    size = ctypes.c_size_t(ctypes.sizeof(value))
    ctypes.set_errno(0)
    if system.sysctlbyname(name.encode(), ctypes.byref(value), ctypes.byref(size), None, 0) != 0:
        raise OSError(ctypes.get_errno(), 'sysctl query failed: ' + name)
    if size.value != ctypes.sizeof(value):
        raise RuntimeError('Unexpected sysctl result size: ' + name)
    return value


def host_snapshot():
    if sys.platform != 'darwin':
        values = dict(line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())
        total = int(values['MemTotal'].split()[0]) * 1024
        available = int(values['MemAvailable'].split()[0]) * 1024
        percentage = 100 * available / total
        limits = []
        unified = [line[3:] for line in Path('/proc/self/cgroup').read_text().splitlines()
                   if line.startswith('0::')]
        mount = Path('/sys/fs/cgroup')
        if unified and (mount/'cgroup.controllers').is_file():
            if len(unified) != 1 or '..' in Path(unified[0]).parts:
                raise RuntimeError('Invalid unified cgroup path')
            group = mount/unified[0].lstrip('/')
            if not group.is_dir():
                raise RuntimeError('Current unified cgroup is inaccessible')
            while True:
                maximum = group/'memory.max'
                if maximum.is_file():
                    text = maximum.read_text().strip()
                    if text != 'max':
                        limit = int(text)
                        current = int((group/'memory.current').read_text())
                        if limit <= 0 or current < 0:
                            raise RuntimeError('Invalid cgroup memory accounting')
                        percentage = min(percentage, 100*max(0, limit-current)/limit)
                        events = {key: int(value) for key, value in
                                  (line.split() for line in (group/'memory.events').read_text().splitlines())}
                        limits.append({'path': str(group), 'limit_bytes': limit,
                                       'current_bytes': current, 'events': events})
                if group == mount:
                    break
                group = group.parent
        elif Path('/.dockerenv').exists():
            raise RuntimeError('Docker memory accounting requires an accessible cgroup v2 hierarchy')
        return {'available_host_percent': percentage,
                'physical_available_host_percent': 100 * available / total,
                'host_total_bytes': total, 'host_available_bytes': available,
                'effective_cgroup_limits': limits,
                'monitor_backend': 'linux_meminfo_cgroup_v2'}
    free = ctypes.c_int(-1)
    ctypes.set_errno(0)
    if system.memorystatus_get_level(ctypes.byref(free)) != 0:
        raise OSError(ctypes.get_errno(), 'memorystatus_get_level failed')
    if not 0 <= free.value <= 100:
        raise RuntimeError('Invalid kernel memory-availability percentage')
    pressure = checked_sysctl('kern.memorystatus_vm_pressure_level', ctypes.c_uint32()).value
    swap = checked_sysctl('vm.swapusage', SwapUsage())
    total = checked_sysctl('hw.memsize', ctypes.c_uint64()).value
    if swap.used > swap.total or swap.available > swap.total or not total:
        raise RuntimeError('Invalid kernel memory or swap accounting')
    return {'available_host_percent': float(free.value), 'macos_pressure_level': pressure,
            'host_total_bytes': total, 'host_swap_total_bytes': swap.total,
            'host_swap_used_bytes': swap.used, 'host_swap_available_bytes': swap.available,
            'monitor_backend': 'macos_kernel_memorystatus_libproc'}


def children(parent):
    # PROC_PPID_ONLY = 6 and proc_listpids returns bytes, as declared by the
    # installed macOS SDK's libproc.h. Only the owned process subtree is read.
    capacity = 64
    while capacity <= 16384:
        buffer = (ctypes.c_int * capacity)()
        size = ctypes.sizeof(buffer)
        ctypes.set_errno(0)
        count = proc.proc_listpids(6, parent, buffer, size)
        if count < 0:
            error = ctypes.get_errno()
            if error == errno.ESRCH:
                return set()
            raise OSError(error, 'proc_listpids failed for owned process')
        if count == 0 and ctypes.get_errno() not in {0, errno.ESRCH}:
            raise OSError(ctypes.get_errno(), 'proc_listpids failed for owned process')
        if count % ctypes.sizeof(ctypes.c_int) or count > size:
            raise RuntimeError('Invalid proc_listpids result')
        if count < size:
            return {pid for pid in buffer[:count // ctypes.sizeof(ctypes.c_int)] if pid > 0}
        capacity *= 2
    raise RuntimeError('Owned process has too many children to monitor safely')


def resident_bytes(pid):
    info = TaskInfo()
    ctypes.set_errno(0)
    count = proc.proc_pidinfo(pid, 4, 0, ctypes.byref(info), ctypes.sizeof(info))
    if count == ctypes.sizeof(info):
        return info.resident_size
    if count == 0:
        if ctypes.get_errno() == errno.ESRCH:
            return 0
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return 0
    raise OSError(ctypes.get_errno(), 'proc_pidinfo failed for live owned process')


def owned_tree(root):
    if sys.platform != 'darwin':
        page_size = os.sysconf('SC_PAGE_SIZE')
        owned, pending = {root}, [root]
        while pending:
            parent = pending.pop()
            directory = Path('/proc')/str(parent)/'task'
            try:
                tasks = list(directory.iterdir())
            except (FileNotFoundError, ProcessLookupError):
                continue
            if len(tasks) > 16384:
                raise RuntimeError('Owned process has too many threads to monitor safely')
            owned_children = set()
            for task in tasks:
                try:
                    owned_children.update(int(value) for value in (task/'children').read_text().split())
                except (FileNotFoundError, ProcessLookupError):
                    continue
            if any(child <= 0 for child in owned_children) or len(owned | owned_children) > 16384:
                raise RuntimeError('Invalid or oversized owned process tree')
            new = owned_children - owned
            owned.update(new)
            pending.extend(new)
        rss = 0
        for pid in owned:
            try:
                fields = (Path('/proc')/str(pid)/'statm').read_text().split()
            except (FileNotFoundError, ProcessLookupError):
                continue
            if len(fields) < 2 or int(fields[1]) < 0:
                raise RuntimeError('Invalid owned-process memory accounting')
            rss += (int(fields[1])*page_size + 1023)//1024
        return owned, rss
    owned, pending = {root}, [root]
    while pending:
        new = children(pending.pop()) - owned
        if len(owned) + len(new) > 16384:
            raise RuntimeError('Invalid or oversized owned process tree')
        owned.update(new)
        pending.extend(new)
    return owned, sum((resident_bytes(pid) + 1023) // 1024 for pid in owned)


def process_running(pid):
    """A Linux zombie holds a PID but cannot execute or retain user memory."""
    if sys.platform != 'darwin':
        try:
            status = (Path('/proc')/str(pid)/'stat').read_text()
        except (FileNotFoundError, ProcessLookupError):
            return False
        closing = status.rfind(')')
        if closing < 0 or int(status.split('(', 1)[0]) != pid:
            raise RuntimeError('Invalid owned-process status')
        fields = status[closing+1:].split()
        if not fields:
            raise RuntimeError('Missing owned-process state')
        return fields[0] not in {'Z', 'X'}
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
