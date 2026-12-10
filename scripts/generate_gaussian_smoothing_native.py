# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
import json
from pathlib import Path
j=json.loads(Path('scripts/gaussian-smoothing-fixtures.json').read_text())
def vector(values,kind):
 def item(x):
  if kind=='float':return f'Float.ofBits {x}'
  if kind=='option':return 'none' if x is None else f'some {x}'
  return str(x)
 chunks=['#['+','.join(item(v) for v in values[i:i+16])+']' for i in range(0,len(values),16)] or ['#[]']
 proof='by rfl' if len(chunks)==1 else 'by simp only [Array.size_append]; rfl'
 return '⟨('+ ' ++ '.join(chunks)+'),'+proof+'⟩'
def q(value):return '('+value+')'
def vector_case(c):
 p=j['profiles'][c['profile']];n=len(p['centers_bits'])
 return '⟨'+','.join([str(n),vector(p['centers_bits'],'float'),f'Float.ofBits {p["scale_bits"]}',vector(c['words'],'word'),vector(c['bits'],'word'),vector(c['partial_bits'],'option'),str(c['label'])])+'⟩'
def confidence_case(c):
 p=j['profiles'][c['profile']];n=len(p['centers_bits'])
 fields=[str(n),vector(p['centers_bits'],'float'),f'Float.ofBits {p["scale_bits"]}',str(c['trials']),vector(c['words'],'word'),str(c['failures'])]
 fields += [q(c[k]) for k in ['level','epsilon','threshold']]+[str(c['fuel'])]+[q(c[k]) for k in ['lower','upper','radius']]+[str(c[k]).lower() for k in ['gate','accepted']]
 return '⟨'+','.join(fields)+'⟩'
def batch(name,typ,cases,render):
 text=[];names=[]
 for i in range(0,len(cases),4):
  label=f'{name}{i//4}';names.append(label)
  text.append(f'def {label} : Array {typ} := #[\n'+',\n'.join(render(c) for c in cases[i:i+4])+']\n')
 return ''.join(text),names
v,vnames=batch('vectors','VectorCase',j['cases'],vector_case)
c,cnames=batch('confidence','ConfidenceCase',j['confidence'],confidence_case)
s=Path('scripts/native_reference_templates/GaussianSmoothing.lean.in').read_text()+v+c
s+='\ndef run : IO Unit := do\n'
for i,name in enumerate(vnames):s+=f'  for index in List.finRange {name}.size do checkVector ({4*i}+index.val) {name}[index.val]\n'
for i,name in enumerate(cnames):s+=f'  for index in List.finRange {name}.size do checkConfidence ({4*i}+index.val) {name}[index.val]\n'
nan=0x7ff8000000000000;inf=0x7ff0000000000000;sign=1<<63
profiles=[(x,0x3ff0000000000000) for x in [nan,inf,sign|inf]]+[(0,x) for x in [0,sign,0xbff0000000000000,nan,inf,sign|inf]]
for i,(center,scale) in enumerate(profiles):s+=f'  checkFailure {i} (Float.ofBits {center}) (Float.ofBits {scale})\n'
for i,size in enumerate([31,33,0]):s+=f'  checkReader {i} {size}\n'
resources=[(1,16,'0','1/4','1/2',12),(1,16,'1','1/4','1/2',12),
 (1,16,'1/20','-1','1/2',12),(1,16,'1/20','1','1/2',12),(1,16,'1/20','1/4','0',12),
 (1,16,'1/20','1/4','1/2',129),(8193,1,'1/20','1/4','1/2',12),
 (0,100001,'1/20','1/4','1/2',12),(1001,1000,'1/20','1/4','1/2',12)]
for i,(n,t,level,eps,threshold,fuel) in enumerate(resources):s+=f'  checkResource {i} {n} {t} ({level}) ({eps}) ({threshold}) {fuel}\n'
s+='\nend GaussianSmoothingNativeReference\n\n'
import argparse
parser=argparse.ArgumentParser();parser.add_argument('--output',required=True);args=parser.parse_args()
p=Path(args.output);assert not p.exists();p.write_text(s)
print('GAUSSIAN NATIVE GENERATED',len(j['cases']),len(j['confidence']),len(profiles),len(resources))
