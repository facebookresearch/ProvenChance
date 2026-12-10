# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Render checked Gumbel and exact DDG fallback cases into one hybrid native suite."""
from fractions import Fraction as F
from pathlib import Path
import argparse,json
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
target=parser.parse_args().output
if target.exists():raise RuntimeError('refusing overwrite')
g=json.loads(Path('scripts/speculative-gumbel-fixtures.json').read_text())
f=json.loads(Path('scripts/speculative-hybrid-fixtures.json').read_text())
source=Path('scripts/native_reference_templates/SpeculativeHybrid.lean.in').read_text()
source+='\n'+Path('scripts/native_reference_templates/SpeculativeHybridExtra.lean.in').read_text()
def array(v):return '#['+','.join(map(str,v))+']'
def optional(v):return 'none' if v is None else 'some '+str(v).lower()
def rational(v):
 q=F(v);return f'({q.numerator} : Rat)/{q.denominator}'
rows=[]
for c in g['cases']:
 p=g['profiles'][c['profile']]
 rows.append({**c,'pbits':p['pbits'],'qbits':p['qbits'],'logits_bits':p['logits_bits'],'draft':c['draft_stage'],'fallback':False})
for c in f['cases']:
 rows.append({**c,'logits_bits':[],'scores_bits':[],'draft':c['draft'] if c['draft'] is not None else 0,'fallback':True})
for index,c in enumerate(rows):
 chunks=[]
 for start in range(0,len(c['words']),16):
  name=f'words_{index}_{start//16}';chunks.append(name);source+=f'\ndef {name} : Array UInt64 := '+array(c['words'][start:start+16])+'\n'
 words=' ++ '.join(chunks) if chunks else '#[]'
 source+=f'\ndef fixture_{index} : Fixture := {{\n  name := '+json.dumps(c['name'])+'\n  pbits := '+array(c['pbits'])+'\n  qbits := '+array(c['qbits'])+'\n  logitsBits := '+array(c['logits_bits'])+'\n  words := '+words+'\n  scoresBits := '+array(c['scores_bits'])+'\n  fuel := '+str(c['fuel'])+'\n  draft := '+str(c['draft'])+'\n  output := '+optional(c['output'])+'\n  accepted := '+optional(c['accepted'])+'\n  cost := '+str(c['cost'])+'\n  errorBudget := '+rational(c['error_budget'])+'}\n'
source+='\ndef run : IO Unit := do\n'
for i,c in enumerate(rows):source+=f'  '+('runFallback' if c['fallback'] else 'runCase')+f' fixture_{i}\n'
source+='  readerFailures\n  hybridFailures\n  IO.println "260/260 hybrid speculative cases passed"\n\nend SpeculativeHybridNativeReference\n\n'
target.write_text(source)
print('GENERATED HYBRID NATIVE FIXTURES',len(rows),flush=True)
