# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Exact Fraction lag-one estimators with three retained-buffer executions."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'scripts'))
from path_coupling_reference import profiles,joint
from cftp_reference import draw

def execute(profile,initial,reward,words,start):
    position=start
    def category(probabilities):
        nonlocal position
        value,cost=draw(probabilities,words,position,4096)
        assert value is not None,'Fixture DDG execution did not finish'
        position+=cost
        return value
    x0=category(initial);y0=category(initial);x=category(profile['rows'][x0]);y=y0
    estimate=reward[x0]+reward[x]-reward[y];time=1
    while x!=y:
        assert time<1024,'Fixture meeting trace exceeded reference cap'
        matrix=joint(profile,x,y)
        choice=category([q for row in matrix for q in row])
        x,y=divmod(choice,profile['n'])
        estimate+=reward[x]-reward[y]
        time+=1
    reads=max(0,(position+63)//64-1)
    return position,{'estimate':estimate,'time':time,'cost':position-start,
        'offset':64 if position and position%64==0 else position%64,
        'reads':reads,'requests':7+reads,'word':words[reads]}

def generate(output):
    all_profiles=[];cases=[]
    for family,base in enumerate(profiles()):
        n=base['n'];rate=base['rate']
        target=[(base['rows'][0][j]-(rate if j==0 else F(0)))/(1-rate) for j in range(n)]
        assert sum(target)==1
        assert all(sum(target[i]*base['rows'][i][j] for i in range(n))==target[j] for j in range(n))
        for initial_variant in range(2):
            initial=[F(int(j==0)) for j in range(n)] if initial_variant==0 else [F(j+1,n*(n+1)//2) for j in range(n)]
            for reward_variant in range(2):
                reward=[F((-1)**j*(j+1),j+2) for j in range(n)] if reward_variant==0 else [F(0)]*n
                profile_index=len(all_profiles)
                all_profiles.append({**base,'target':target,'initial':initial,'reward':reward})
                for offset in [0,17,63,64]:
                    for seed in range(12):
                        name=f'profile-{profile_index}-offset-{offset}-seed-{seed}'
                        words=[int.from_bytes(hashlib.sha256(f'unbiased-mcmc:{name}:{i}'.encode()).digest()[:8],'little') for i in range(128)]
                        position=offset;states=[]
                        for _ in range(3):
                            position,state=execute(base,initial,reward,words,position);states.append(state)
                        needed=max(1,(position+63)//64)+1
                        cases.append({'name':name,'profile':profile_index,'offset':offset,'words':words[:needed],'states':states})
    def encode(value):
        if isinstance(value,F):return [value.numerator,value.denominator]
        if isinstance(value,list):return [encode(x) for x in value]
        if isinstance(value,dict):return {k:encode(v) for k,v in value.items()}
        return value
    p=Path(output);assert not p.exists()
    p.write_text(json.dumps({'reference':'Exact Fraction DDG and lag-one meeting loop. Generation caps only verify these terminating fixtures; the Lean runtime has no imposed fuel or meeting budget.','profiles':encode(all_profiles),'cases':encode(cases)},indent=2,sort_keys=True)+'\n')
    print('INDEPENDENT UNBIASED MCMC REFERENCE',len(cases),'cases',3*len(cases),'executions',flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path)
    generate(parser.parse_args().output)
