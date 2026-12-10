# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent integer IEEE arithmetic and two-precision Gumbel log oracle."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,sys
import mpmath as mp
sys.path.insert(0,str(Path(__file__).resolve().parent))
from binary64_reference import decode,round_bits,add,divide,SIGN,INFINITY

def real(q):
 q=F(q);return mp.mpf(q.numerator)/q.denominator

def rounded_log(bits):
 q=decode(bits);assert q>0
 answers=[]
 for digits in [180,220]:
  with mp.workdps(digits):
   value=mp.log(real(q));rounded=round_bits(F(mp.nstr(value,mp.mp.dps)))
   if value:
    adjacent=rounded+(-1 if rounded&SIGN else 1)
    midpoint=(decode(rounded)+decode(adjacent))/2
    assert abs(value-real(midpoint))>mp.mpf('1e-80'),'log rounding boundary too close'
   answers.append(rounded)
 assert answers[0]==answers[1],'independent precision disagreement'
 return answers[0]

_cache={}
def noise(word):
 code=word>>32
 if code not in _cache:
  point=round_bits(F(2*code+1,1<<33));first=rounded_log(point)
  clock=first^SIGN;second=rounded_log(clock);result=second^SIGN
  _cache[code]={'code':code,'point_bits':point,'first_log_bits':first,
   'clock_bits':clock,'second_log_bits':second,'noise_bits':result}
 return _cache[code]

def stored(q):return round_bits(F(q))
PROFILES=[
 ('single',[stored(0)],stored(1)),('ties',[stored(0)]*4,stored(1)),
 ('mixed',[stored(-7),stored(0),stored(3)],stored(1)),
 ('range',[stored(-1024),stored(1024)],stored(1)),
 ('temperature',[stored(-2),stored(1),stored(4)],stored(F(1,2))),
 ('positive_subnormal',[1,2,3],stored(1)),
 ('negative_subnormal',[SIGN|1,SIGN|2,0],stored(1)),
 ('subnormal_temperature',[1,2,3],1),
 ('small_division',[stored('1e-308'),stored('-1e-308'),stored('0')],stored('1e-308')),
 ('signed_zero',[0,SIGN],stored(1)),
 ('sixteen',[stored(F(i-8,4)) for i in range(16)],stored(3)),
 ('sixty_four',[stored(F((i*37)%97-48,8)) for i in range(64)],stored(7)),
]

def word(profile,index,pattern):
 if pattern=='zero':return 0
 if pattern=='ones':return (1<<64)-1
 if pattern=='half':return 1<<63
 if pattern=='ascending':return ((index*2654435761)&((1<<32)-1))<<32
 if pattern=='descending':return (((1<<32)-1-index*2654435761)&((1<<32)-1))<<32
 return int.from_bytes(hashlib.sha256(f'gumbel:{profile}:{index}:{pattern}'.encode()).digest()[:8],'little')

def build():
 profiles=[];cases=[]
 for number,(name,values,temp) in enumerate(PROFILES):
  scaled=[divide(v,temp) for v in values];assert all(abs(decode(v))<=1024 for v in scaled)
  budget=min(F(1),sum((abs(decode(v))+75)/ (1<<53)+F(1,1<<33) for v in scaled))
  profiles.append({'name':name,'logits_bits':values,'temperature_bits':temp,'scaled_bits':scaled,'budget':str(budget)})
  for pattern in ['zero','ones','half','ascending','descending','hash']:
   words=[word(number,i,pattern) for i in range(len(values))]
   noises=[noise(w) for w in words]
   scores=[add(v,n['noise_bits']) for v,n in zip(scaled,noises)]
   label=max(range(len(scores)),key=lambda i:(decode(scores[i]),-i))
   cases.append({'profile':number,'pattern':pattern,'words':words,'intermediates':noises,
    'scores_bits':scores,'label':label,'budget':str(budget)})
 assert len(cases)==72
 return {'scope':'Independent 180/220-digit log oracle; exact integer/rational IEEE division, addition and lexicographic argmax; native test evidence, not a kernel proof of Python',
  'mpmath_version':mp.__version__,'profiles':profiles,'cases':cases,
  'max_vocabulary_budget':str(F(150000)* (F(1099,1<<53)+F(1,1<<33)))}

if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
 target=parser.parse_args().output;assert not target.exists()
 data=build();target.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
 print('GUMBEL INDEPENDENT REFERENCE',len(data['cases']),sum(len(c['words']) for c in data['cases']),flush=True)
