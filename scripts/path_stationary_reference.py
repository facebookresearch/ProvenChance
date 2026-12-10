# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact stationary powers and mixing-budget native references."""
from pathlib import Path
from fractions import Fraction as F
import json

def generate(output_path, profiles_path):
    D=json.loads(Path(profiles_path).read_text())
    def q(x):return F(*x)
    def encode(x):return [x.numerator,x.denominator]
    rows=[]
    for k,p in enumerate(D['profiles']):
     n=p['n'];r=q(p['rate']);kernel=[[q(x) for x in row] for row in p['rows']]
     target=[(kernel[0][b]-(r if b==0 else F(0)))/(1-r) for b in range(n)]
     assert sum(target)==1 and all(x>=0 for x in target)
     assert [sum(target[a]*kernel[a][b] for a in range(n)) for b in range(n)]==target
     cases=[]
     for a in range(n):
      distribution=[F(int(i==a)) for i in range(n)]
      for power in range(33):
       if power in [0,1,2,4,8,16,32]:
        bound=r**power*sum(target[b]*q(p['metric'][a][b]) for b in range(n))
        for event in range(1<<n):
         pe=sum(distribution[b] for b in range(n) if event>>b&1)
         pi=sum(target[b] for b in range(n) if event>>b&1)
         assert abs(pe-pi)<=bound
        cases.append({'start':a,'power':power,'distribution':[encode(x) for x in distribution],'bound':encode(bound)})
       distribution=[sum(distribution[x]*kernel[x][b] for x in range(n)) for b in range(n)]
     rows.append({'family':k,'target':[encode(x) for x in target],'cases':cases})
    p=Path(output_path);assert not p.exists();p.write_text(json.dumps({'reference':'Exact Fraction transition powers, invariant vector and every finite-state event mixing inequality.','profiles':rows},indent=2,sort_keys=True)+'\n')

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--profiles", required=True, type=Path)
    args = parser.parse_args()
    generate(args.output, args.profiles)
