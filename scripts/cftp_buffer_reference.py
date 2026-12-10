# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent sequential CFTP reference for partially consumed word buffers."""
import hashlib,json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent))
from cftp_reference import PROFILES,run

def generate(target):
    rows=[]
    for offset in [0,17,63,64]:
        for k,(weights,maps,initial) in enumerate(PROFILES):
            name=f'kernel-{k}-offset-{offset}'
            words=[int.from_bytes(hashlib.sha256(f'cftp-buffer:{name}:{j}'.encode()).digest()[:8],'little') for j in range(20)]
            position=offset
            results=[]
            for call in range(3):
                output,cost=run(weights,maps,initial,64,32,words,position)
                position+=cost
                word_index=(position-1)//64 if position>0 else 0
                next_word=max(1,(position+63)//64)
                final_offset=position-64*word_index if position>0 else 0
                if cost==0:
                    final_offset=offset if call==0 else results[-1]['offset']
                results.append({'output':output,'cost':cost,'offset':final_offset,'new_reads':next_word-1,'requests':7+next_word-1})
            rows.append({'name':name,'weights':weights,'maps':maps,'initial':initial,'initial_word':words[0],'initial_offset':offset,'next_words':words[1:],'results':results})
    target=Path(target)
    assert not target.exists(),'Refusing to overwrite frozen reference'
    target.write_text(json.dumps({'reference':'Independent Fraction DDG and backward maps; three sequential runs preserve partially consumed buffers, initial request counter seven.','cases':rows},sort_keys=True,indent=2)+'\n')
    print('INDEPENDENT CFTP BUFFER REFERENCE',len(rows),flush=True)

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    generate(parser.parse_args().output)
