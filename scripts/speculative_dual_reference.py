# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact two-buffer DDG and exhaustive joint-law references."""
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import speculative_reference as base

def dual_step(pbits, qbits, left, right, fuel):
    p, q = base.normalized(pbits), base.normalized(qbits)
    draft, used = base.ddg(q, left, 0, fuel)
    extra = 0
    slot = None
    if draft is not None:
        overlap = [min(a, b) for a, b in zip(p, q)]
        residual = 1 - sum(overlap, Fraction(0))
        if residual == 0:
            slot = 0
        else:
            probabilities = [overlap[draft] * residual] + [
                (q[draft] - overlap[draft]) * (p[j] - overlap[j]) for j in range(len(p))]
            total = sum(probabilities, Fraction(0))
            assert total > 0
            slot, extra = base.ddg([x / total for x in probabilities], right, 0, fuel)
    result = {'draft': None, 'output': None, 'accepted': None, 'cost': used + extra}
    if slot is not None:
        result.update(draft=draft, output=draft if slot == 0 else slot - 1, accepted=slot == 0)
    return {**result, 'draft_stage': draft, 'draft_cost': used, 'correction_cost': extra}

def signature(result):
    return result['draft'], result['output'], result['accepted'], result['cost']

def generate(output):
    output = Path(output)
    if output.exists():
        raise RuntimeError('refusing overwrite')
    distributions = [([1], [1]), ([1, 0], [0, 1]), ([1, 1], [1, 1]),
        ([1, 3], [3, 1]), ([1, 2, 4], [4, 2, 1]), ([0, 1, 2], [2, 1, 0]),
        ([1, 1, 1], [1, 2, 3]), ([0.25, 0.5, 1], [1, 0.25, 0.5]),
        ([1e308, 1e308], [1e308, 5e307]),
        ([base.float_q(1), 1, 0], [1, base.float_q(1), 0])]
    rows = []
    for index, (p, q) in enumerate(distributions):
        pb, qb = list(map(base.bits, p)), list(map(base.bits, q))
        for fuel in [0, 1, 2, 8, 16, 64, 128, 1024, 4096]:
            width = (2 * fuel + 63) // 64
            for pattern in ['hash', 'zero', 'ones', 'opposite']:
                name = f'profile-{index}-fuel-{fuel}-{pattern}'
                words = [int.from_bytes(hashlib.sha256(f'dual-{name}-{i}'.encode()).digest()[:8], 'little')
                         for i in range(2 * width)]
                if pattern == 'zero': words = [0] * len(words)
                if pattern == 'ones': words = [base.MASK] * len(words)
                if pattern == 'opposite': words = [0] * width + [base.MASK] * width
                rows.append({'name': name, 'pbits': pb, 'qbits': qb, 'fuel': fuel,
                    'words': words, **dual_step(pb, qb, words[:width], words[width:], fuel)})
    exhaustive = []
    for index, (p, q) in enumerate(distributions[1:5]):
        pb, qb = list(map(base.bits, p)), list(map(base.bits, q))
        for fuel in range(6):
            sequential, dual = Counter(), Counter()
            width = (2 * fuel + 63) // 64
            for mask in range(1 << (2 * fuel)):
                sequential[signature(base.step(pb, qb, [mask] * width, fuel))] += 1
                left = [mask & ((1 << fuel) - 1)] * width
                right = [mask >> fuel] * width
                dual[signature(dual_step(pb, qb, left, right, fuel))] += 1
            assert sequential == dual, (index, fuel)
            exhaustive.append({'profile': index + 1, 'fuel': fuel, 'fair_bit_tapes': 1 << (2 * fuel),
                'joint_outcome_cost_masses': [
                    {'draft': k[0], 'output': k[1], 'accepted': k[2], 'cost': k[3],
                     'numerator': count, 'denominator': 1 << (2 * fuel)}
                    for k, count in sorted(dual.items(), key=lambda row: repr(row[0]))]})
    output.write_text(json.dumps({'reference': 'Exact Fraction conditional DDG; disjoint LSB-first key buffers; exhaustive full optional outcome/cost law compared with chronological execution',
        'cases': rows, 'exhaustive_joint_law_cases': exhaustive}, indent=2, sort_keys=True) + '\n')
    print('INDEPENDENT DUAL SPECULATIVE REFERENCE', len(rows), len(exhaustive), flush=True)

if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    generate(parser.parse_args().output)
