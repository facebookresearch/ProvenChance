# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact conditional DDG reference for stored binary64 weights."""
from fractions import Fraction
import json,struct,hashlib
from pathlib import Path
MASK=(1<<64)-1

def float_q(bits):
    value=struct.unpack('<d',struct.pack('<Q',bits))[0]
    if not (value>=0 and value<float('inf')): raise ValueError('inadmissible weight')
    return Fraction(*value.as_integer_ratio())

def normalized(bits):
    values=[float_q(x) for x in bits]
    total=sum(values,Fraction(0))
    if total<=0:raise ValueError('nonpositive total')
    return [x/total for x in values]

def ddg(probabilities,words,offset,fuel):
    pure=next((i for i,p in enumerate(probabilities) if p==1),None)
    if pure is not None:return pure,0
    state=0
    for depth in range(1,fuel+1):
        leaves=[i for i,p in enumerate(probabilities) if ((p.numerator<<depth)//p.denominator)-2*((p.numerator<<(depth-1))//p.denominator)==1]
        bit=(words[(offset+depth-1)//64]>>((offset+depth-1)%64))&1
        child=state*2+bit
        if child<len(leaves):return leaves[child],depth
        state=child-len(leaves)
    return None,fuel

def step(pbits,qbits,words,fuel):
    p,q=normalized(pbits),normalized(qbits)
    draft,used=ddg(q,words,0,fuel)
    if draft is None:return {'draft':None,'output':None,'accepted':None,'cost':used}
    overlap=[min(a,b) for a,b in zip(p,q)]
    residual=1-sum(overlap)
    if residual==0:slot,extra=0,0
    else:
        conditional=[overlap[draft]*residual]+[(q[draft]-overlap[draft])*(p[j]-overlap[j]) for j in range(len(p))]
        total=sum(conditional)
        if total<=0:raise AssertionError('sampled zero draft')
        slot,extra=ddg([x/total for x in conditional],words,used,fuel)
    if slot is None:return {'draft':None,'output':None,'accepted':None,'cost':used+extra}
    return {'draft':draft,'output':draft if slot==0 else slot-1,'accepted':slot==0,'cost':used+extra}

def bits(value):return struct.unpack('<Q',struct.pack('<d',value))[0]

def words_for(case,fuel):
    return [int.from_bytes(hashlib.sha256(f'speculative-{case}-{j}'.encode()).digest()[:8],'little') for j in range((2*fuel+63)//64)]

def generate(target):
    distributions=[([1],[1]),([1,0],[0,1]),([1,1],[1,1]),([1,3],[3,1]),([1,2,4],[4,2,1]),([0,1,2],[2,1,0]),([1,1,1],[1,2,3]),([0.25,0.5,1],[1,0.25,0.5]),([1e308,1e308],[1e308,5e307]),([struct.unpack('<d',struct.pack('<Q',1))[0],1,0],[1,struct.unpack('<d',struct.pack('<Q',1))[0],0])]
    rows=[]
    for k,(p,q) in enumerate(distributions):
        for fuel in [0,1,2,8,16,64,128]:
            for pattern in ['hash','zero','ones']:
                name=f'profile-{k}-fuel-{fuel}-{pattern}'
                words=words_for(name,fuel)
                if pattern=='zero':words=[0]*len(words)
                if pattern=='ones':words=[MASK]*len(words)
                pb,qb=list(map(bits,p)),list(map(bits,q))
                rows.append({'name':name,'pbits':pb,'qbits':qb,'fuel':fuel,'words':words,**step(pb,qb,words,fuel)})
    for n in [16,128]:
        p=[bits(1)]*n;q=[bits(1+(i%3)) for i in range(n)]
        for fuel in [8,32,128]:
            name=f'vocabulary-{n}-fuel-{fuel}';words=words_for(name,fuel)
            rows.append({'name':name,'pbits':p,'qbits':q,'fuel':fuel,'words':words,**step(p,q,words,fuel)})
    target=Path(target)
    if target.exists():raise RuntimeError('refusing overwrite')
    target.write_text(json.dumps({'reference':'independent Fraction DDG, exact stored binary64 normalization, LSB-first finite word stream, actual consumed-prefix continuation','cases':rows},sort_keys=True,indent=2)+'\n')
    print('INDEPENDENT SPECULATIVE REFERENCE',len(rows))
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    generate(parser.parse_args().output)
