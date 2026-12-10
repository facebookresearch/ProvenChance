# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Render frozen independent two-buffer reference vectors into Lean fixtures."""
import json
from pathlib import Path

data = json.loads(Path('scripts/speculative-dual-fixtures.json').read_text())
source = Path('scripts/native_reference_templates/SpeculativeDual.lean.in').read_text()
import argparse
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
target=parser.parse_args().output
if target.exists():
    raise RuntimeError('refusing overwrite')

def array(values):
    return '#[' + ','.join(map(str, values)) + ']'

def optional(value):
    if value is None: return 'none'
    if isinstance(value, bool): return 'some ' + str(value).lower()
    return 'some ' + str(value)

for first in range(0, len(data['cases']), 4):
    source += f'\ndef fixtures_{first//4} : Array Fixture := #[\n'
    rows = []
    for row in data['cases'][first:first+4]:
        rows.append('  { name := '+json.dumps(row['name'])+', pbits := '+array(row['pbits'])+
            ', qbits := '+array(row['qbits'])+', words := '+array(row['words'])+
            ', fuel := '+str(row['fuel'])+', draft := '+optional(row['draft'])+
            ', output := '+optional(row['output'])+', accepted := '+optional(row['accepted'])+
            ', cost := '+str(row['cost'])+', draftStage := '+optional(row['draft_stage'])+
            ', draftCost := '+str(row['draft_cost'])+', correctionCost := '+str(row['correction_cost'])+' }')
    source += ',\n'.join(rows)+'\n]\n'
source += '\ndef run : IO Unit := do\n'
for first in range(0, len(data['cases']), 4):
    source += f'  for fixture in fixtures_{first//4} do runCase fixture\n'
source += '  readerFailures\n  codecCases\n  IO.println "360/360 dual speculative cases, eight reader/profile failures, seven codec cases and one allocation failure passed"\n'
source += '\nend SpeculativeDualNativeReference\n\n'
target.write_text(source)
print('GENERATED DUAL NATIVE FIXTURES', len(data['cases']), flush=True)
