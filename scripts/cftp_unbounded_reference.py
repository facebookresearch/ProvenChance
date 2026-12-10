# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Exact Fraction reference for unbounded DDG CFTP and retained buffers."""
import hashlib,json
from pathlib import Path
from cftp_reference import PROFILES,validate,draw


def generate(target):
    TARGET=Path(target)
    assert not TARGET.exists(),'Refusing to overwrite frozen unbounded fixtures'
    rows=[]
    for kernel,(weights,maps,initial) in enumerate(PROFILES+[([1],[[0]],[1])]):
        for seed in range(40 if kernel<4 else 1):
            for offset in [0,17,63,64]:
                name=f'kernel-{kernel}-seed-{seed}-offset-{offset}'
                words=[int.from_bytes(hashlib.sha256(f'cftp-unbounded:{name}:{j}'.encode()).digest()[:8],'little') for j in range(128)]
                q,_,_=validate(weights,maps,initial)
                position=offset;states=[]
                for call in range(3):
                    current=list(range(len(initial)));start=position;maps_used=0
                    while True:
                        assert maps_used<10000,'Independent reference did not coalesce within its safety cap'
                        choice,cost=draw(q,words,position,len(words)*64-position)
                        assert choice is not None,'Independent fixture exhausted its finite source'
                        position+=cost;maps_used+=1
                        current=[current[old] for old in maps[choice]]
                        if len(set(current))==1: break
                    final_offset=64 if position and position%64==0 else position%64
                    reads=max(0,(position+63)//64-1)
                    states.append({'output':current[0],'cost':position-start,'maps':maps_used,'final_offset':final_offset,'new_reads':reads,'requests':7+reads})
                rows.append({'name':name,'weights':weights,'maps':maps,'initial':initial,'words':words,'initial_offset':offset,'states':states})
    # This sequence distinguishes the required backward composition order.
    weights,maps,initial=PROFILES[0];q,_,_=validate(weights,maps,initial)
    position=0;current=list(range(2));maps_used=0
    while len(set(current))>1:
        choice,cost=draw(q,[6],position,64-position);assert choice is not None
        position+=cost;maps_used+=1;current=[current[old] for old in maps[choice]]
    assert (current[0],position,maps_used)==(1,4,2)
    TARGET.write_text(json.dumps({'reference':'Exact Fraction DDG floors; unbounded draw until a leaf; recent-after-older CFTP until first coalescence; three successive shared-buffer runs. Safety caps generate fixtures only and are absent from the tested Lean unbounded loop.','cases':rows,'order_witness':{'weights':weights,'maps':maps,'initial':initial,'word':6,'output':1,'cost':4,'maps_used':2}},indent=2,sort_keys=True)+'\n')
    print('INDEPENDENT UNBOUNDED CFTP REFERENCE',len(rows),flush=True)

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    generate(parser.parse_args().output)
