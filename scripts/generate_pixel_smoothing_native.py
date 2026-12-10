# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Render independently computed pixel certificate fixtures without overwriting."""
import argparse,json
from pathlib import Path
j=json.loads(Path('scripts/pixel-smoothing-fixtures.json').read_text())
def vector(values,kind='UInt64'):
 items=[f'Float.ofBits {v}' if kind=='Float' else str(v) for v in values]
 chunks=['#['+','.join(items[i:i+16])+']' for i in range(0,len(items),16)]
 proof='by rfl' if len(chunks)==1 else 'by simp only [Array.size_append]; rfl'
 return '⟨('+ ' ++ '.join(chunks)+'),'+proof+'⟩'
def case(c):
 p=j['profiles'][c['profile']];fields=[str(len(p['pixels'])),vector(p['pixels'],'UInt8'),f'Float.ofBits {p["scale_bits"]}',str(c['trials']),vector(c['words']),str(c['label']),str(c['failures'])]
 fields += ['('+c[k]+')' for k in ['level','epsilon','threshold']]+[str(c['fuel'])]
 fields += ['('+c[k]+')' for k in ['lower','upper','radius']]+[str(c['accepted']).lower()]
 return '⟨'+','.join(fields)+'⟩'
s=Path('scripts/native_reference_templates/PixelSmoothing.lean.in').read_text();names=[]
for i,c in enumerate(j['cases']):
 name=f'case{i}';names.append(name);s+=f'\ndef {name} : PixelCase := '+case(c)+'\n'
s+='\ndef run : IO Unit := do\n'
for i,name in enumerate(names):s+=f'  checkCase {i} {name}\n'
for c in j['quantization']:s+=f'  checkQuantization {c["bits"]} {c["pixel"]}\n'
s+='  checkAllPixels\n'
nan=0x7ff8000000000000;inf=0x7ff0000000000000;sign=1<<63
for i,scale in enumerate([0,sign,0xbff0000000000000,nan,inf,sign|inf]):s+=f'  checkProfile {i} (Float.ofBits {scale})\n'
for i,size in enumerate([0,1,31,33]):s+=f'  checkReader {i} {size}\n'
resources=[(1,1,'0','1/4','1/2',12),(1,1,'1','1/4','1/2',12),(1,1,'1/20','-1','1/2',12),
 (1,1,'1/20','1','1/2',12),(1,1,'1/20','1/4','0',12),(1,1,'1/20','1/4','1/2',129),
 (8193,0,'1/20','1/4','1/2',12),(0,100001,'1/20','1/4','1/2',12),(1000,1000,'1/20','1/4','1/2',12)]
for i,(n,t,l,e,r,f) in enumerate(resources):s+=f'  checkResource {i} {n} {t} ({l}) ({e}) ({r}) {f}\n'
s+='\nend PixelNativeReference\n\n'
p=argparse.ArgumentParser();p.add_argument('--output',required=True);a=p.parse_args();target=Path(a.output);assert not target.exists();target.write_text(s)
print('PIXEL NATIVE GENERATED',len(j['cases']),len(j['quantization']),6,4,len(resources),flush=True)
