# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent selected-class Gaussian and exact confidence fixture oracle."""
from fractions import Fraction as F
from pathlib import Path
import importlib.util,json

spec=importlib.util.spec_from_file_location('gaussian_reference', Path(__file__).with_name('gaussian_smoothing_reference.py'))
g=importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)

def build():
 profiles=[{'name':name,'centers_bits':centers,'scale_bits':scale}
           for name,centers,scale in g.PROFILE_INPUTS]
 cases=[]
 for index in [0,1,2,3,4,7]:
  _,centers,scale=g.PROFILE_INPUTS[index]
  for pilot_pattern in ['quarter','hash']:
   for trials in [0,16]:
    tickets=[[g.ticket(index,0,i,pilot_pattern) for i in range(len(centers))]]
    tickets += [[g.ticket(index,t+1,i,'hash') for i in range(len(centers))] for t in range(trials)]
    outputs=[[g.reference(t,g.decode(c),g.decode(scale))['bits'] for t,c in zip(row,centers)] for row in tickets]
    label=g.classify(outputs[0])
    failures=sum(g.classify(row)!=label for row in outputs[1:])
    level=F(1,20);epsilon=F(1,4);fuel=12
    lower,upper=g.endpoints(trials,failures,level,fuel)
    for threshold in [F(1,2),F(2)]:
     with g.mp.workdps(180):
      gate=threshold>0 and g.cdf(threshold)<g.m(1-epsilon-F(len(centers),1<<128))
     cases.append({'profile':index,'pilot_pattern':pilot_pattern,'trials':trials,
      'words':[w for row in tickets for t in row for w in g.words(t)],'label':label,
      'failures':failures,'level':str(level),'epsilon':str(epsilon),'threshold':str(threshold),
      'fuel':fuel,'lower':str(lower),'upper':str(upper),'radius':str(g.decode(scale)*threshold),
      'gate':gate,'accepted':gate and upper<=epsilon})
 assert len(cases)==48 and {c['label'] for c in cases}=={0,1}
 assert any(c['accepted'] for c in cases) and any(not c['accepted'] for c in cases)
 return {'scope':'Independent 180/220-digit Gaussian oracle with exact rational confidence endpoints for pilot-selected classes; Python is test evidence, not a kernel proof',
         'mpmath_version':g.mp.__version__,'profiles':profiles,'cases':cases}

if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
 target=parser.parse_args().output;assert not target.exists()
 result=build();target.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
 print('GAUSSIAN CHOSEN REFERENCE',len(result['cases']),sum(c['accepted'] for c in result['cases']),flush=True)
