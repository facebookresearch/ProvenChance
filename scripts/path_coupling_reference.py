# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact sparse path gluing and finite DDG shared-buffer fixtures."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json
from cftp_reference import draw

def glue(first,second,middle):
 n=len(middle)
 return [[sum((first[a][b]*second[b][c]/middle[b] if middle[b] else F(0)) for b in range(n)) for c in range(n)] for a in range(n)]

def profiles():
 result=[]
 for n,rate,target in [(1,F(0),[F(1)]),(2,F(1,2),[F(1,2)]*2),(3,F(1,2),[F(1,3)]*3),(4,F(1,3),[F(i,10) for i in range(1,5)])]:
  rows=[[(1-rate)*target[b]+(rate if a==b else F(0)) for b in range(n)] for a in range(n)]
  metric=[[F(abs(a-b)) for b in range(n)] for a in range(n)]
  edges=[]
  for a in range(n):
   for b in range(n):
    if abs(a-b)==1:
     w=[[(1-rate)*target[x] if x==y else F(0) for y in range(n)] for x in range(n)]
     w[a][b]+=rate
     edges.append({'start':a,'finish':b,'weights':w})
  paths=[[list(range(a+1,b+1)) if a<b else list(range(a-1,b-1,-1)) for b in range(n)] for a in range(n)]
  result.append({'n':n,'rate':rate,'rows':rows,'metric':metric,'edges':edges,'paths':paths})
 return result

def joint(profile,a,b):
 n=profile['n'];rows=profile['rows']
 end=profile['paths'][a][b]
 w=[[rows[b][x] if x==y else F(0) for y in range(n)] for x in range(n)]
 for index in range(len(end)-1,-1,-1):
  start=a if index==0 else end[index-1];finish=end[index]
  edge=next(e['weights'] for e in profile['edges'] if (e['start'],e['finish'])==(start,finish))
  w=glue(edge,w,rows[finish])
 assert all(sum(w[x])==rows[a][x] for x in range(n))
 assert all(sum(w[x][y] for x in range(n))==rows[b][y] for y in range(n))
 assert sum(w[x][y]*profile['metric'][x][y] for x in range(n) for y in range(n))<=profile['rate']*profile['metric'][a][b]
 return w


def generate(target):
    cases=[];data=profiles()
    for family,profile in enumerate(data):
     n=profile['n']
     for a in range(n):
      for b in range(n):
       weights=[q for row in joint(profile,a,b) for q in row]
       for fuel in [0,1,2,8,64,128]:
        for offset in [0,17,63,64]:
         name=f'family-{family}-pair-{a}-{b}-fuel-{fuel}-offset-{offset}'
         words=[int.from_bytes(hashlib.sha256(f'path:{name}:{i}'.encode()).digest()[:8],'little') for i in range(9)]
         pos=offset;states=[]
         for _ in range(3):
          value,cost=draw(weights,words,pos,fuel);pos+=cost
          reads=max(0,(pos+63)//64-1)
          states.append({'output':None if value is None else [value//n,value%n],'cost':cost,'offset':64 if pos and pos%64==0 else pos%64,'reads':reads,'requests':7+reads,'word':words[reads]})
         cases.append({'name':name,'family':family,'start':a,'finish':b,'fuel':fuel,'offset':offset,'words':words,'states':states})
    
    def encode(value):
     if isinstance(value,F):return [value.numerator,value.denominator]
     if isinstance(value,list):return [encode(x) for x in value]
     if isinstance(value,dict):return {k:encode(v) for k,v in value.items()}
     return value
    p=Path(target);assert not p.exists()
    p.write_text(json.dumps({'reference':'Exact Fraction gluing with checked marginals and metric costs; independent DDG floors; three successive shared-buffer runs.','profiles':encode(data),'cases':cases},indent=2,sort_keys=True)+'\n')
    print('INDEPENDENT PATH REFERENCE',len(cases),flush=True)

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    generate(parser.parse_args().output)
