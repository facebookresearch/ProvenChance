# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact input/IEEE rounding and 180/220-digit Gaussian references.
The reference is a native test oracle, not a claimed kernel proof.
"""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,math,sys
import mpmath as mp
sys.path.insert(0,str(Path(__file__).resolve().parent))
from binary64_reference import decode,round_bits,SIGN,INFINITY
N=1<<256
TAIL=1<<116
OVERFLOW=F((1<<1024)-(1<<970))
def m(q):
 q=F(q);return mp.mpf(q.numerator)/q.denominator
def cdf(q):
 x=m(q)
 if x>40:return mp.mpf(1)
 if x< -40:return mp.mpf(0)
 return mp.erfc(-x/mp.sqrt(2))/2
def boundary(bits,upper):
 negative=bool(bits&SIGN);mag=bits&(SIGN-1)
 if mag==INFINITY:
  return None if upper!=negative else (-OVERFLOW if negative else OVERFLOW)
 if mag==0:
  if negative:return F(0) if upper else -F(1,1<<1075)
  return F(1,1<<1075) if upper else F(0)
 other=bits+(-1 if upper==negative else 1)
 if (other&(SIGN-1))==INFINITY:return -OVERFLOW if negative else OVERFLOW
 return (decode(bits)+decode(other))/2

def partial(ticket,center,sigma):
 if ticket<TAIL or ticket+1>N-TAIL:return None
 a=mp.mpf(ticket)/N;b=mp.mpf(ticket+1)/N;u=(a+b)/2
 x=m(center)+m(sigma)*mp.sqrt(2)*mp.erfinv(2*u-1)
 bits=round_bits(F(mp.nstr(x,mp.mp.dps)))
 lower,upper=boundary(bits,False),boundary(bits,True)
 lo=mp.mpf(0) if lower is None else cdf((lower-center)/sigma)
 hi=mp.mpf(1) if upper is None else cdf((upper-center)/sigma)
 if a<lo or hi<b:return None
 margin=min(a-lo,hi-b)
 if margin<=mp.mpf(1)/10**78:
  raise ValueError('Reference too near an enclosure boundary')
 return bits

def reference(ticket,center,sigma):
 with mp.workdps(180):a=partial(ticket,center,sigma)
 with mp.workdps(220):b=partial(ticket,center,sigma)
 assert a==b,'Independent precision disagreement'
 return {'partial_bits':a,'bits':0 if a is None else a}
def words(ticket):return [(ticket>>(64*i))&((1<<64)-1) for i in range(4)]
def ticket(profile,trial,coordinate,pattern):
 if pattern=='zero':return 0
 if pattern=='ones':return N-1
 if pattern=='quarter':return N//4
 if pattern=='three_quarters':return 3*N//4
 return int.from_bytes(hashlib.sha256(f'{profile}:{trial}:{coordinate}'.encode()).digest(),'little')
def classify(bits):
 if not bits:return 1
 b=bits[0]
 return int(not (b&SIGN) and (b&(SIGN-1))!=0)
def endpoints(trials,failures,level,fuel):
 if failures>=trials:return [F(1),F(1)]
 lower,upper=F(0),F(1)
 for _ in range(fuel):
  middle=(lower+upper)/2
  c=sum(F(math.comb(trials,k))*middle**k*(1-middle)**(trials-k) for k in range(failures+1))
  if c<level:upper=middle
  else:lower=middle
 return [lower,upper]

def stored(q):return round_bits(F(q))
PROFILE_INPUTS=[
 ('empty',[],stored(1)),('standard',[stored(0)],stored(1)),
 ('positive',[stored(2)],stored(1)),('negative',[stored(-2)],stored(1)),
 ('two',[stored(2),stored(-3)],stored('0.5')),
 ('large_location',[INFINITY-1],stored(1)),('large_scale',[stored(0)],INFINITY-1),
 ('positive_subnormal',[1],1),('negative_subnormal',[SIGN|1],1),('zero_subnormal',[0],1),
 ('small_vector',[stored('1e-308'),stored('-1e-308'),stored('1e-300')],stored('1e-308')),
 ('eight',[stored(F(i-3,2)) for i in range(8)],stored(3)),
]
def build():
 cases=[];profiles=[]
 for index,(name,centers,scale) in enumerate(PROFILE_INPUTS):
  profiles.append({'name':name,'centers_bits':centers,'scale_bits':scale})
  for pattern in ['zero','ones','quarter','three_quarters','hash']:
   tickets=[ticket(index,0,i,pattern) for i in range(len(centers))]
   results=[reference(t,decode(c),decode(scale)) for t,c in zip(tickets,centers)]
   cases.append({'profile':index,'pattern':pattern,'words':[w for t in tickets for w in words(t)],
    'bits':[r['bits'] for r in results],'partial_bits':[r['partial_bits'] for r in results],
    'label':classify([r['bits'] for r in results])})
 confidence=[]
 for index in [0,2,4,7]:
  name,centers,scale=PROFILE_INPUTS[index]
  for trials in [0,1,4,16]:
   for threshold in [F(1,2),F(2)]:
    pattern='hash';ticket_rows=[[ticket(index,t,i,pattern) for i in range(len(centers))] for t in range(trials)]
    outputs=[[reference(t,decode(c),decode(scale))['bits'] for t,c in zip(row,centers)] for row in ticket_rows]
    failures=sum(classify(row)!=1 for row in outputs);level=F(1,20);epsilon=F(1,4);fuel=12
    lower,upper=endpoints(trials,failures,level,fuel)
    with mp.workdps(180):gate=threshold>0 and cdf(threshold)<m(1-epsilon-F(len(centers),1<<128))
    confidence.append({'profile':index,'trials':trials,'words':[w for row in ticket_rows for t in row for w in words(t)],
     'failures':failures,'level':str(level),'epsilon':str(epsilon),'threshold':str(threshold),'fuel':fuel,
     'lower':str(lower),'upper':str(upper),'radius':str(decode(scale)*threshold),'gate':gate,'accepted':gate and upper<=epsilon})
 return {'scope':'Independent high-precision Gaussian and integer/rational IEEE references; exact Clopper-Pearson endpoints; not a kernel proof of Python',
  'mpmath_version':mp.__version__,'profiles':profiles,'cases':cases,'confidence':confidence}
if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
 target=parser.parse_args().output;assert not target.exists()
 result=build();target.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
 print('GAUSSIAN REFERENCE',len(result['cases']),'vectors',len(result['confidence']),'confidence cases',flush=True)
