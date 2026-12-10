# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact pixel quantization, Gaussian and confidence references."""
from fractions import Fraction as F
from pathlib import Path
import importlib.util,json
spec=importlib.util.spec_from_file_location('gaussian_pixel_oracle',Path(__file__).with_name('gaussian_smoothing_reference.py'));g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)

def quantize(q):return max(0,min(255,(F(q)+F(1,2)).numerator//(F(q)+F(1,2)).denominator))
def classify(bits):return int(sum(quantize(g.decode(b)) for b in bits)>=128*len(bits))

def build():
 quantization=[]
 for q in [F(-300),F(-1),F(-1,2),F(0),F(1,2),F(3,2),F(253,2),F(255,2),F(257,2),F(509,2),F(511,2),F(300)]:
  bits=g.round_bits(q);quantization.append({'bits':bits,'pixel':quantize(g.decode(bits))})
 for bits in [0,g.SIGN,1,g.SIGN|1,g.INFINITY,g.SIGN|g.INFINITY,0x7ff8000000000000]:
  quantization.append({'bits':bits,'pixel':0})
 profiles=[];cases=[]
 for name,pixels in [('dark',[0,32,64]),('border',[127,128,129]),('bright',[192,224,255])]:
  for scale in [F(1,2),F(1),F(4)]:
   number=len(profiles);profiles.append({'name':name,'pixels':pixels,'scale_bits':g.round_bits(scale)})
   for trials in [0,4,16]:
    rows=[[g.ticket(number,t,i,'hash') for i in range(len(pixels))] for t in range(trials+1)]
    outputs=[[g.reference(ticket,F(pixel),scale)['bits'] for ticket,pixel in zip(row,pixels)] for row in rows]
    label=classify(outputs[0]);failures=sum(classify(row)!=label for row in outputs[1:])
    level=F(1,20);epsilon=F(1,4);threshold=F(1,2);fuel=12;lower,upper=g.endpoints(trials,failures,level,fuel)
    with g.mp.workdps(180):gate=g.cdf(threshold)<g.m(1-epsilon-F(len(pixels),1<<128))
    cases.append({'profile':number,'trials':trials,'words':[w for row in rows for ticket in row for w in g.words(ticket)],
     'label':label,'failures':failures,'level':str(level),'epsilon':str(epsilon),'threshold':str(threshold),'fuel':fuel,
     'lower':str(lower),'upper':str(upper),'radius':str(scale*threshold),'accepted':gate and upper<=epsilon})
 assert len(cases)==27 and {c['label'] for c in cases}=={0,1}
 assert any(c['accepted'] for c in cases) and any(not c['accepted'] for c in cases)
 return {'scope':'Independent exact pixel quantization and integer IEEE/high-precision Gaussian oracle with exact rational confidence endpoints; native test evidence rather than kernel proofs',
  'mpmath_version':g.mp.__version__,'quantization':quantization,'profiles':profiles,'cases':cases}

if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
 target=parser.parse_args().output;assert not target.exists();data=build();target.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
 print('PIXEL SMOOTHING INDEPENDENT REFERENCES',len(data['quantization']),len(data['cases']),sum(c['accepted'] for c in data['cases']),flush=True)
