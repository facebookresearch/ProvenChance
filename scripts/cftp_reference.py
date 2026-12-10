# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact rational CFTP reference and finite-word fixtures."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path

MASK = (1 << 64) - 1
PROFILES = [
    ([1,1,1,1], [[0,1],[1,0],[0,0],[1,1]], [1,1]),
    ([3,1,2], [[0,1],[0,0],[1,1]], [1,2]),
    ([3,1,1,1], [[0,1,2],[0,0,0],[1,1,1],[2,2,2]], [1,1,1]),
    ([1,1,1,1,1], [[1,2,3,0],[0,0,0,0],[1,1,1,1],[2,2,2,2],[3,3,3,3]], [1,1,1,1]),
]

def normalize(weights):
    assert weights and all(x >= 0 for x in weights) and sum(weights) > 0
    return [Fraction(x, sum(weights)) for x in weights]

def validate(weights, maps, initial):
    q, p = normalize(weights), normalize(initial)
    n = len(p)
    assert len(q) == len(maps) and all(len(m) == n for m in maps)
    assert all(0 <= image < n for m in maps for image in m)
    incoming = [sum((q[j]*p[i] for j,m in enumerate(maps) for i in range(n) if m[i] == out), Fraction(0)) for out in range(n)]
    assert incoming == p
    failure = sum((q[j] for j,m in enumerate(maps) if len(set(m)) > 1),Fraction(0))
    assert 0 <= failure < 1
    return q,p,failure

def draw(q, words, start, fuel):
    for i,mass in enumerate(q):
        if mass == 1:
            return i,0
    cursor = 0
    for depth in range(1, fuel+1):
        digits = [i for i,p in enumerate(q) if (p*2**depth).__floor__()-2*(p*2**(depth-1)).__floor__() == 1]
        position = start+depth-1
        branch = 2*cursor+((words[position//64]>>(position%64))&1)
        if branch < len(digits):
            return digits[branch],depth
        cursor = branch-len(digits)
    return None,fuel

def run(weights, maps, initial, fuel, budget, words, offset=0):
    q,p,failure = validate(weights,maps,initial)
    current = list(range(len(p)))
    used = 0
    for _ in range(budget):
        choice,cost = draw(q,words,offset+used,fuel)
        used += cost
        if choice is None:
            return None,used
        current = [current[older] for older in maps[choice]]
        if len(set(current)) == 1:
            return current[0],used
    return None,used

def generate(target):
    assert not target.exists(), 'Refusing to overwrite frozen reference'
    rows = []
    for k,(weights,maps,initial) in enumerate(PROFILES):
        for fuel in [0,1,2,16,128]:
            for budget in [0,1,2,8,32]:
                for pattern in ['hash','zero','ones']:
                    name = f'kernel-{k}-fuel-{fuel}-budget-{budget}-{pattern}'
                    count = (fuel*budget+63)//64
                    words = [int.from_bytes(hashlib.sha256(f'cftp:{name}:{j}'.encode()).digest()[:8],'little') for j in range(count)]
                    if pattern == 'zero': words = [0]*count
                    if pattern == 'ones': words = [MASK]*count
                    output,cost = run(weights,maps,initial,fuel,budget,words)
                    q,p,failure = validate(weights,maps,initial)
                    bound = min(Fraction(1),budget*Fraction(len(q)-1,2**fuel)+failure**budget)
                    rows.append({'name':name,'weights':weights,'maps':maps,'initial':initial,'fuel':fuel,'budget':budget,'words':words,'output':output,'cost':cost,'error_numerator':bound.numerator,'error_denominator':bound.denominator})
    weights,maps,initial = PROFILES[0]
    output,cost = run(weights,maps,initial,2,2,[6])
    assert (output,cost) == (1,4)
    rows.append({'name':'backward-order-witness','weights':weights,'maps':maps,'initial':initial,'fuel':2,'budget':2,'words':[6],'output':output,'cost':cost,'error_numerator':1,'error_denominator':1})
    target.write_text(json.dumps({'reference':'Independent Fraction stationarity and categorical DDG; recent composed after older; exact finite LSB-first word prefixes and total cost.','cases':rows},indent=2,sort_keys=True)+'\n')
    print('INDEPENDENT CFTP REFERENCE',len(rows),flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    generate(parser.parse_args().output)
