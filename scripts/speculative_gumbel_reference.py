# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent stored-weight Gumbel proposal and exact conditional DDG oracle."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,importlib.util,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import speculative_reference as correction
from binary64_reference import decode,add,round_bits
spec=importlib.util.spec_from_file_location('gumbel_reference',Path(__file__).with_name('gumbel_reference.py'))
gumbel=importlib.util.module_from_spec(spec);spec.loader.exec_module(gumbel)
PROFILES=[('single',[1],[1]),('equal',[1,1],[1,1]),('reverse',[1,3],[3,1]),
 ('non_dyadic',[1,2,4],[4,2,1]),('target_zeros',[0,1,2],[2,1,1]),
 ('fractional',[F(1,4),F(1,2),1],[1,F(1,4),F(1,2)]),
 ('draft_range',[1,1],[F(1,1<<33),1<<33]),
 ('target_overflow',[F('1e308'),F('1e308')],[1,2])]

def build():
 profiles=[];cases=[]
 for number,(name,p,q) in enumerate(PROFILES):
  pbits=[round_bits(F(v)) for v in p];qbits=[round_bits(F(v)) for v in q]
  logits=[gumbel.rounded_log(v) for v in qbits]
  proposal=min(F(1),sum((abs(decode(v))+109)/(1<<53)+F(1,1<<33) for v in logits))
  profiles.append({'name':name,'pbits':pbits,'qbits':qbits,'logits_bits':logits,'proposal_error':str(proposal)})
  pnorm,qnorm=correction.normalized(pbits),correction.normalized(qbits)
  overlap=[min(a,b) for a,b in zip(pnorm,qnorm)];residual=1-sum(overlap,F(0))
  for fuel in [0,1,8,64,4096]:
   width=(2*fuel+63)//64
   for pattern in ['hash','zero','ones','opposite']:
    key=f'{name}-{fuel}-{pattern}'
    words=[int.from_bytes(hashlib.sha256(f'weighted-gumbel:{key}:{i}'.encode()).digest()[:8],'little') for i in range(len(q)+width)]
    if pattern=='zero':words=[0]*len(words)
    if pattern=='ones':words=[correction.MASK]*len(words)
    if pattern=='opposite':words=[0]*len(q)+[correction.MASK]*width
    noises=[gumbel.noise(w) for w in words[:len(q)]]
    scores=[add(v,z['noise_bits']) for v,z in zip(logits,noises)]
    draft=max(range(len(scores)),key=lambda i:(decode(scores[i]),-i))
    if residual==0:
     slot,used=0,0
    else:
     probs=[overlap[draft]*residual]+[(qnorm[draft]-overlap[draft])*(pnorm[j]-overlap[j]) for j in range(len(q))]
     total=sum(probs,F(0));assert total>0
     slot,used=correction.ddg([v/total for v in probs],words[len(q):],0,fuel)
    cases.append({'name':key,'profile':number,'fuel':fuel,'words':words,'intermediates':noises,'scores_bits':scores,
      'draft_stage':draft,'output':None if slot is None else draft if slot==0 else slot-1,
      'accepted':None if slot is None else slot==0,'cost':used,
      'error_budget':str(proposal+F(len(q),1<<fuel))})
 assert len(cases)==160
 return {'scope':'180/220-digit correctly rounded log oracle and exact rational IEEE scores; exact Fraction conditional DDG on a disjoint complete correction buffer; independent native evidence, not a kernel proof of Python','mpmath_version':gumbel.mp.__version__,'profiles':profiles,'cases':cases}

if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
 target=parser.parse_args().output
 if target.exists():raise RuntimeError('refusing overwrite')
 data=build();target.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
 print('INDEPENDENT WEIGHTED GUMBEL SPECULATIVE REFERENCE',len(data['cases']),flush=True)
