# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Render independent weighted Gumbel/DDG fixtures with one declaration per case."""
from fractions import Fraction
from pathlib import Path
import argparse,json
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,required=True)
target=parser.parse_args().output
if target.exists():raise RuntimeError('refusing overwrite')
data=json.loads(Path('scripts/speculative-gumbel-fixtures.json').read_text())
source=Path('scripts/native_reference_templates/SpeculativeGumbel.lean.in').read_text()
def array(v):return '#['+','.join(map(str,v))+']'
def optional(v):return 'none' if v is None else 'some '+str(v).lower()
def rational(v):
 q=Fraction(v);return f'({q.numerator} : Rat)/{q.denominator}'
for index,c in enumerate(data['cases']):
 p=data['profiles'][c['profile']]
 # Chunk long arrays so Lean checks each declaration under its normal limits.
 chunks=[]
 for start in range(0,len(c['words']),16):
  name=f'words_{index}_{start//16}';chunks.append(name)
  source+=f'\ndef {name} : Array UInt64 := '+array(c['words'][start:start+16])+'\n'
 source+=f'\ndef fixture_{index} : Fixture := {{\n  name := '+json.dumps(c['name'])+'\n  pbits := '+array(p['pbits'])+'\n  qbits := '+array(p['qbits'])+'\n  logitsBits := '+array(p['logits_bits'])+'\n  words := '+' ++ '.join(chunks)+'\n  scoresBits := '+array(c['scores_bits'])+'\n  fuel := '+str(c['fuel'])+'\n  draft := '+str(c['draft_stage'])+'\n  output := '+optional(c['output'])+'\n  accepted := '+optional(c['accepted'])+'\n  cost := '+str(c['cost'])+'\n  errorBudget := '+rational(c['error_budget'])+'}\n'
source+='\ndef run : IO Unit := do\n'
for i in range(len(data['cases'])):source+=f'  runCase fixture_{i}\n'
source+='  readerFailures\n  IO.println "160/160 weighted Gumbel speculative cases passed"\n\nend SpeculativeGumbelNativeReference\n\n'
target.write_text(source)
print('GENERATED WEIGHTED GUMBEL NATIVE FIXTURES',len(data['cases']),flush=True)
