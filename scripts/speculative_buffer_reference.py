# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent sequential DDG reference with a caller's partial word buffer."""
from pathlib import Path
from fractions import Fraction
import json,sys
from speculative_reference import normalized,ddg,bits,words_for

def step_at(pb,qb,words,fuel,offset):
    p,q=normalized(pb),normalized(qb)
    draft,used=ddg(q,words,offset,fuel)
    if draft is None:return None,used
    overlap=[min(a,b) for a,b in zip(p,q)]
    residual=1-sum(overlap)
    if residual==0:slot,extra=0,0
    else:
        weights=[overlap[draft]*residual]+[(q[draft]-overlap[draft])*(p[j]-overlap[j]) for j in range(len(p))]
        total=sum(weights)
        slot,extra=ddg([x/total for x in weights],words,offset+used,fuel)
    if slot is None:return None,used+extra
    return [draft,draft if slot==0 else slot-1,slot==0],used+extra

def generate(target):
    rows=[]
    for offset in [0,17,63,64]:
        for case in range(6):
            name=f'partial-{offset}-{case}'
            words=words_for(name,256);cursor=0 if offset==64 else offset
            outputs=[]
            for _ in range(3):
                result,cost=step_at(list(map(bits,[1,2,4])),list(map(bits,[4,1,2])),words,64,cursor)
                outputs.append({'result':result,'cost':cost});cursor+=cost
            initial=0 if offset==64 else 1
            rows.append({'name':name,'offset':offset,'words':words,'outputs':outputs,
                'requests':max(0,(cursor+63)//64-initial),'final_offset':64 if cursor%64==0 else cursor%64})
    p=Path(target);assert not p.exists();p.write_text(json.dumps({'reference':'Independent Fraction DDG at the actual bit cursor across three sequential corrections and caller-owned partial word buffers.','cases':rows},sort_keys=True,indent=2)+'\n')
    print('BUFFER REFERENCE',len(rows))

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    generate(parser.parse_args().output)
