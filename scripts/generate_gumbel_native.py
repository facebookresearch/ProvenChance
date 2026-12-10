# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Render independent Gumbel IEEE fixtures without overwriting evidence."""
import argparse,json
from pathlib import Path
j=json.loads(Path('scripts/gumbel-fixtures.json').read_text())
def vector(values,is_float=False):
 items=[f'Float.ofBits {v}' if is_float else str(v) for v in values]
 chunks=['#['+','.join(items[i:i+16])+']' for i in range(0,len(items),16)]
 proof='by rfl' if len(chunks)==1 else 'by simp only [Array.size_append]; rfl'
 return '⟨('+ ' ++ '.join(chunks)+'),'+proof+'⟩'
def case(c):
 p=j['profiles'][c['profile']];fields=[str(len(c['words'])-1),vector(p['logits_bits'],True),f'Float.ofBits {p["temperature_bits"]}',vector(p['scaled_bits']),vector(c['words'])]
 fields += [vector([r[k] for r in c['intermediates']]) for k in ['point_bits','first_log_bits','clock_bits','second_log_bits','noise_bits']]
 fields += [vector(c['scores_bits']),str(c['label']),'('+c['budget']+')']
 return '⟨'+','.join(fields)+'⟩'
s=Path('scripts/native_reference_templates/Gumbel.lean.in').read_text();names=[]
for i in range(0,len(j['cases']),1):
 name=f'cases{i}';names.append(name)
 s+=f'\ndef {name} : Array GumbelCase := #[\n'+',\n'.join(case(c) for c in j['cases'][i:i+1])+']\n'
s+='\ndef run : IO Unit := do\n'
for i,name in enumerate(names):s+=f'  for index in List.finRange {name}.size do checkCase ({i}+index.val) {name}[index.val]\n'
for i,size in enumerate([0,1,15,17,24]):s+=f'  checkReader {i} {size}\n'
nan=0x7ff8000000000000;inf=0x7ff0000000000000;sign=1<<63;one=0x3ff0000000000000
profiles=[(x,one,'Gumbel logits must be finite and their stored temperature-scaled values must have magnitude at most 1024') for x in [nan,inf,sign|inf,0x4090040000000000]]
profiles += [(0,x,'Gumbel temperature must be finite') for x in [nan,inf,sign|inf]]
profiles += [(0,x,'Gumbel temperature must be positive') for x in [0,sign,0xbff0000000000000]]
profiles += [(one,1,'Gumbel logits must be finite and their stored temperature-scaled values must have magnitude at most 1024')]
for i,(value,temp,message) in enumerate(profiles):s+=f'  checkProfile {i} (Float.ofBits {value}) (Float.ofBits {temp}) {json.dumps(message)}\n'
s+='  checkResource 150000\n  checkResource 150001\n  checkLargeArgmax\n  checkArrayEntry\n'
s+='\nend GumbelNativeReference\n\n'
p=argparse.ArgumentParser();p.add_argument('--output',required=True);a=p.parse_args();target=Path(a.output);assert not target.exists();target.write_text(s)
print('GUMBEL NATIVE GENERATED',len(j['cases']),5,len(profiles),2,flush=True)
