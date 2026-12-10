# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent cached-DDG fallback cases for admitted zero/extreme draft weights."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,importlib.util,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import speculative_reference as base
spec=importlib.util.spec_from_file_location('dual_oracle',Path(__file__).with_name('speculative_dual_reference.py'))
dual=importlib.util.module_from_spec(spec);spec.loader.exec_module(dual)
PROFILES=[('zero_draft',[1,3],[0,1]),('subnormal_draft',[1,1],[base.float_q(1),1]),
 ('large_draft',[1,2],[1<<40,1]),('overflow_total',[F('1e308'),F('1e308')],[F('1e308'),F('1e308')]),
 ('mixed_zero_range',[0,1,3],[0,1<<40,1])]
def build():
 rows=[]
 for name,p,q in PROFILES:
  pb,qb=list(map(base.bits,p)),list(map(base.bits,q))
  for fuel in [0,1,8,64,4096]:
   width=(2*fuel+63)//64
   for pattern in ['hash','zero','ones','opposite']:
    label=f'{name}-{fuel}-{pattern}'
    words=[int.from_bytes(hashlib.sha256(f'hybrid-ddg:{label}:{i}'.encode()).digest()[:8],'little') for i in range(2*width)]
    if pattern=='zero':words=[0]*len(words)
    if pattern=='ones':words=[base.MASK]*len(words)
    if pattern=='opposite':words=[0]*width+[base.MASK]*width
    rows.append({'name':label,'pbits':pb,'qbits':qb,'words':words,'fuel':fuel,
     'error_budget':str(F(2*len(q)-1,1<<fuel)),**dual.dual_step(pb,qb,words[:width],words[width:],fuel)})
 assert len(rows)==100
 return {'scope':'Independent exact Fraction dual-key cached-DDG fallback for zero, subnormal and extreme stored weights; native test evidence rather than a kernel proof of Python','cases':rows}
if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
 target=parser.parse_args().output
 if target.exists():raise RuntimeError('refusing overwrite')
 data=build();target.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
 print('INDEPENDENT HYBRID FALLBACK REFERENCE',len(data['cases']),flush=True)
