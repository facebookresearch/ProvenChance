#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Measure paired, source-bound Lean proofs without modifying certified module parts."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile
import time

from contracts import CanonicalGraph, ExportGraph
from verification import ROOT, require, sha256, source_fingerprint

PAIRS = ['discrete_measurability', 'nonlinear_drift_measurability', 'finite_integrability',
         'finite_prefix_freshness', 'assembled_freshness', 'symbolic_prefix_freshness',
         'conditional_prefix', 'three_coin_probability']


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=ROOT/'StochasticTests/RandAlgBench.lean')
    parser.add_argument('--export', type=Path, default=ROOT/'.lake/certification/library-and-proof-tests.ndjson')
    parser.add_argument('--output', type=Path, default=ROOT/'docs/RANDALG_BENCHMARKS.json')
    parser.add_argument('--repetitions', type=int, default=5)
    args = parser.parse_args()
    require(3 <= args.repetitions <= 20, 'Use between three and twenty fresh proof elaborations')
    require(not args.output.exists(), 'Refusing to overwrite existing measurements; preserve them first')
    fingerprint = source_fingerprint()
    source_digest, export_digest = sha256(args.source), sha256(args.export)
    graph = ExportGraph(args.export)
    canonical = CanonicalGraph(graph)
    paired_types = {}
    for name in PAIRS:
        types = []
        for variant in ['auto', 'manual']:
            declaration = 'Stochastic.RandAlgBench.' + name + '_' + variant
            require(declaration in graph.by_name, 'Certified benchmark theorem missing: ' + declaration)
            kind, value = graph.declarations[graph.by_name[declaration]]
            require(kind == 'thm', 'Benchmark result is not a theorem')
            types.append(canonical.expression(value['type']))
        require(types[0] == types[1], 'The automated/manual exported theorem types differ: ' + name)
        paired_types[name] = types[0]
    original = args.source.read_text()
    require('#count_heartbeats' not in original, 'Certified proof source must be separate from instrumentation')
    instrumented = original.replace('public import ProvenChance\n',
        'public import ProvenChance\npublic meta import Mathlib.Util.CountHeartbeats\n')
    for name in PAIRS:
        for variant in ['auto', 'manual']:
            token = 'theorem ' + name + '_' + variant
            require(instrumented.count(token) == 1, 'Benchmark theorem source coverage differs')
            instrumented = instrumented.replace(token, '#count_heartbeats in\n' + token)
    search = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT,
        text=True, capture_output=True, check=True).stdout.strip()
    lean = subprocess.run(['lake', 'env', 'which', 'lean'], cwd=ROOT,
        text=True, capture_output=True, check=True).stdout.strip()
    environment = {**os.environ, 'LEAN_PATH': search}
    measurements, transcripts = [], []
    with tempfile.TemporaryDirectory(prefix='randalgbench-', dir=ROOT/'.lake') as temporary:
        source = Path(temporary)/'Instrumented.lean'
        source.write_text(instrumented)
        for repetition in range(args.repetitions):
            started = time.perf_counter()
            result = subprocess.run([lean, '--threads=1', '-DautoImplicit=false',
                '-DwarningAsError=true', str(source)], cwd=ROOT, env=environment,
                text=True, capture_output=True, timeout=300)
            seconds = time.perf_counter()-started
            require(result.returncode == 0 and not result.stderr, 'Instrumented proof run failed: ' + result.stdout + result.stderr)
            counts = list(map(int, re.findall(r'(?m)^Used (\d+) heartbeats, which is less than the current maximum of 1000000\.$', result.stdout)))
            require(len(counts) == 16 and len(result.stdout.strip().splitlines()) == 16,
                    'Incomplete counts or unexpected diagnostics in instrumented proof run')
            measurements.append({'wall_seconds': seconds, 'counts': counts})
            transcripts.append(result.stdout)
            print('RANDALGBENCH ELABORATION PASS', repetition+1, 'of', args.repetitions, flush=True)
    rows = []
    for index, name in enumerate(PAIRS):
        auto = [run['counts'][2*index] for run in measurements]
        manual = [run['counts'][2*index+1] for run in measurements]
        rows.append({'task': name, 'exported_theorem_types_identical': True,
                     'automated_heartbeats': auto, 'manual_heartbeats': manual,
                     'automated_median_heartbeats': statistics.median(auto),
                     'manual_median_heartbeats': statistics.median(manual)})
    require(fingerprint == source_fingerprint() and source_digest == sha256(args.source) and
            export_digest == sha256(args.export), 'Benchmark source/export inputs changed during measurement')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps({'schema_version': 1, 'status': 'passed',
        'completed_utc': datetime.now(timezone.utc).isoformat(), 'source_fingerprint': fingerprint,
        'source_sha256': source_digest, 'export_sha256': export_digest,
        'lean_executable_sha256': sha256(Path(lean)), 'pairs': rows,
        'repetitions': args.repetitions, 'measurements': measurements, 'transcripts': transcripts,
        'scope': 'Eight identical exported theorem-type pairs, each freshly elaborated in five isolated Lean processes by default. Manual variants omit ProvenChance side-condition macros; the exact-probability pair compares kernel reduction with symbolic arithmetic. These measurements do not claim universal proof or runtime speedups.'},
        indent=2, sort_keys=True)+'\n')
    print('RANDALGBENCH PASS', len(rows), 'pairs;', args.output, flush=True)


if __name__ == '__main__':
    run()
