# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent full-convolution keys and bounded-cache adaptive generation."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import hashlib,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'scripts'))
from hash_reference import coefficients,polynomial
D=1<<32

def context(history,count,mode):
    if mode==0:return 0
    if mode==1:return len(history)%count
    return (sum((i+1)*token for i,token in enumerate(history))+len(history))%count

def token(history,word,bins,mode):
    value=word*bins//D
    return (value+(sum(history) if mode else 0))%bins

def execute(words,C,H,window,bins,mode,global_cache=False):
    key=coefficients(words);history=[];recent=[];seen=set();escaped=False;addresses=[];replies=[]
    for time in range(H):
        point=context(history,C,mode)
        repeated=point in (seen if global_cache else recent)
        address=C+time if repeated else point
        reply=polynomial(key,address)
        escaped=escaped or (point in seen and point not in recent)
        history.insert(0,token(history,reply,bins,mode))
        recent=([point]+recent)[:window];seen.add(point)
        addresses.append(address);replies.append(reply)
    return {'history':history,'recent':recent,'escaped':escaped,'addresses':addresses,'replies':replies}

def small_exact(H,window):
    # Exactly enumerate the full independent oracle, including all time keys.
    C=2;counts={};escape_count=0;total=2**(C+H)
    for oracle in product(range(2),repeat=C+H):
        history=[];recent=[];seen=set();escaped=False
        for time in range(H):
            point=len(history)%C
            address=C+time if point in recent else point
            escaped=escaped or (point in seen and point not in recent)
            history.insert(0,oracle[address]);recent=([point]+recent)[:window];seen.add(point)
        value=tuple(history);counts[value]=counts.get(value,0)+1;escape_count+=int(escaped)
    model={trace:F(1,2**H) for trace in product(range(2),repeat=H)}
    tv=sum(abs(F(counts.get(trace,0),total)-mass) for trace,mass in model.items())/2
    escape=F(escape_count,total)
    assert tv<=escape and (H>window or tv==0)
    return {'horizon':H,'window':window,'tv':[tv.numerator,tv.denominator],
        'escape':[escape.numerator,escape.denominator],'histories':len(model),'oracles':total}

def generate(output):
    cases=[]
    for words_count in [1,2,4,8,32]:
        for H in sorted({0,1,2*words_count}):
            for C in [1,3,7]:
                for window in sorted({0,1,2,3,H,H+1}):
                    for mode in [0,1,2]:
                        bins=[2,3,11][mode]
                        name=f'words-{words_count}-contexts-{C}-horizon-{H}-window-{window}-mode-{mode}'
                        words=[int.from_bytes(hashlib.sha256(f'window:{name}:{i}'.encode()).digest()[:8],'little') for i in range(words_count)]
                        actual=execute(words,C,H,window,bins,mode);ideal=execute(words,C,H,window,bins,mode,True)
                        assert len(actual['recent'])<=window
                        assert actual['escaped'] or actual['history']==ideal['history']
                        assert len(set(ideal['addresses']))==H
                        assert H>window or not actual['escaped']
                        cases.append({'name':name,'words':words,'contexts':C,'horizon':H,'window':window,'bins':bins,'mode':mode,
                            'actual':actual,'global_history':ideal['history']})
    exact=[small_exact(H,window) for H in range(7) for window in range(H+2)]
    p=Path(output);assert not p.exists()
    p.write_text(json.dumps({'reference':'Exact full carryless convolution and polynomial long division, explicit bounded recent-context cache; separate exhaustive finite-oracle TV/escape checks.','cases':cases,'small_exact':exact},indent=2,sort_keys=True)+'\n')
    print('WINDOW EXACT REFERENCES',len(cases),'native traces;',len(exact),'exhaustive probability cases',flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output',required=True,type=Path)
    generate(parser.parse_args().output)
