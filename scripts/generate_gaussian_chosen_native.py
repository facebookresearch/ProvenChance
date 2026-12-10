# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Render independently computed pilot and confidence fixtures without overwriting."""
import argparse,json
from pathlib import Path
j=json.loads(Path('scripts/gaussian-chosen-fixtures.json').read_text())
def vector(values,is_float=False):
 items=[f'Float.ofBits {v}' if is_float else str(v) for v in values]
 chunks=['#['+','.join(items[i:i+16])+']' for i in range(0,len(items),16)] or ['#[]']
 proof='by rfl' if len(chunks)==1 else 'by simp only [Array.size_append]; rfl'
 return '⟨('+ ' ++ '.join(chunks)+'),'+proof+'⟩'
def case(c):
 p=j['profiles'][c['profile']]
 fields=[str(len(p['centers_bits'])),vector(p['centers_bits'],True),f'Float.ofBits {p["scale_bits"]}',
  str(c['trials']),vector(c['words']),str(c['label']),str(c['failures'])]
 fields += ['('+c[k]+')' for k in ['level','epsilon','threshold']]+[str(c['fuel'])]
 fields += ['('+c[k]+')' for k in ['lower','upper','radius']]+[str(c[k]).lower() for k in ['gate','accepted']]
 return '⟨'+','.join(fields)+'⟩'
s=Path('scripts/native_reference_templates/GaussianChosen.lean.in').read_text()
names=[]
for i in range(0,len(j['cases']),4):
 name=f'chosen{i//4}';names.append(name)
 s+=f'\ndef {name} : Array ChosenCase := #[\n'+',\n'.join(case(c) for c in j['cases'][i:i+4])+']\n'
s+='\ndef run : IO Unit := do\n'
for i,name in enumerate(names):s+=f'  for index in List.finRange {name}.size do checkChosen ({4*i}+index.val) {name}[index.val]\n'
readers=[(1,0,31),(1,1,33),(1,1,0),(2,1,31),(2,2,33),(2,3,0)]
for i,(n,position,size) in enumerate(readers):s+=f'  checkReader {i} {n} {position} {size}\n'
nan=0x7ff8000000000000;inf=0x7ff0000000000000;sign=1<<63
profiles=[(x,0x3ff0000000000000) for x in [nan,inf,sign|inf]]+[(0,x) for x in [0,sign,0xbff0000000000000,nan,inf,sign|inf]]
for i,(center,scale) in enumerate(profiles):s+=f'  checkProfile {i} (Float.ofBits {center}) (Float.ofBits {scale})\n'
resources=[(1,16,'0','1/4','1/2',12),(1,16,'1','1/4','1/2',12),
 (1,16,'1/20','-1','1/2',12),(1,16,'1/20','1','1/2',12),(1,16,'1/20','1/4','0',12),
 (1,16,'1/20','1/4','1/2',129),(8193,0,'1/20','1/4','1/2',12),
 (0,100001,'1/20','1/4','1/2',12),(1000,1000,'1/20','1/4','1/2',12)]
for i,(n,t,level,eps,threshold,fuel) in enumerate(resources):s+=f'  checkResource {i} {n} {t} ({level}) ({eps}) ({threshold}) {fuel}\n'
s+='\nend GaussianChosenNativeReference\n\n'
p=argparse.ArgumentParser();p.add_argument('--output',required=True);a=p.parse_args()
target=Path(a.output);assert not target.exists();target.write_text(s)
print('GAUSSIAN CHOSEN NATIVE GENERATED',len(j['cases']),len(readers),len(profiles),len(resources))
