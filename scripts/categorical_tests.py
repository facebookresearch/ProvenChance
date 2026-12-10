#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact DDG and buffered-execution replay of the categorical CLI."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import json
import struct
import tempfile
import time

from verification import ROOT, process, require
from schema import validate as validate_schema

MASK=(1<<64)-1
FIELDS={"schema_version","version","algorithm","source_protocol","source_mode","reference_source_law",
        "physical_source_law_proved","sampler_law_proved","termination_model","unbounded_entropy_contract",
        "input_float_bits","integer_weights","integer_total","target_probability_exact","query_budget",
        "accepted_atom_probability_exact","per_draw_failure_probability_bound_exact",
        "per_draw_failure_probability_exact","source_words","samples_requested","accepted","fuel_exhaustions",
        "consumed_bits","consumed_words","results","buffer"}


def input_weights(rows: list[str]):
    from math import lcm
    values=[float(row) for row in rows]
    exact=[Fraction(value) for value in values]
    denominator=lcm(*(q.denominator for q in exact))
    weights=[q.numerator*(denominator//q.denominator) for q in exact]
    return values,weights,sum(weights)


def replay(weights: list[int], total: int, words: list[int], count: int, fuel: int|None):
    require(total>0 and all(w>=0 for w in weights),"invalid independent replay weights")
    cursor=0
    results=[]
    deterministic=next((i for i,w in enumerate(weights) if w==total),None)
    for _ in range(count):
        if deterministic is not None:
            results.append({"category":deterministic,"queries":0})
            continue
        residues=weights[:]
        state=queries=0
        category=None
        while fuel is None or queries<fuel:
            require(cursor<len(words)*64,"independent replay tape exhausted")
            bit=(words[cursor//64]>>(cursor%64))&1
            cursor+=1
            queries+=1
            leaves=[i for i,r in enumerate(residues) if 2*r//total==1]
            child=2*state+bit
            if child<len(leaves):
                category=leaves[child]
                break
            state=child-len(leaves)
            residues=[2*r%total for r in residues]
        results.append({"category":category,"queries":queries})
    requests=(cursor+63)//64
    buffer={"word_bits":str(words[requests-1]) if requests else "0",
            "offset":(cursor-1)%64+1 if cursor else 64,"requests":requests}
    return results,cursor,buffer


def check_report(report: dict, rows: list[str], words: list[int], samples: int, fuel: int|None):
    validate_schema(report,"categorical-output.schema.json")
    values,weights,total=input_weights(rows)
    expected,cursor,buffer=replay(weights,total,words,samples,fuel)
    require(set(report)==FIELDS,"categorical report fields changed")
    require(report["algorithm"]=="categorical_binary64_ddg_v1" and report["schema_version"]==1
            and report["source_protocol"]=="buffered_fair_bits_v1" and report["source_mode"]=="recorded_words"
            and report["reference_source_law"]=="infinite IID fair bits"
            and report["physical_source_law_proved"] is False and report["sampler_law_proved"] is True,
            "categorical source/law metadata changed")
    require(report["input_float_bits"]==[str(struct.unpack('<Q',struct.pack('<d',x))[0]) for x in values]
            and report["integer_weights"]==list(map(str,weights)) and report["integer_total"]==str(total),
            "stored bits or exact normalization differ")
    probabilities=[Fraction(w,total) for w in weights]
    require(list(map(Fraction,report["target_probability_exact"]))==probabilities,"target weights differ")
    accepted=sum(item['category'] is not None for item in expected)
    require(report["results"]==expected and report["samples_requested"]==samples
            and report["accepted"]==accepted and report["fuel_exhaustions"]==samples-accepted
            and report["consumed_bits"]==cursor and report["consumed_words"]==buffer['requests']
            and report["buffer"]==buffer and report["source_words"]==list(map(str,words))
            and report["query_budget"]==fuel,"native query execution or retained buffer differs")
    if fuel is None:
        require(report["accepted_atom_probability_exact"] is None
                and report["per_draw_failure_probability_exact"] is None
                and report["per_draw_failure_probability_bound_exact"] is None,"unbounded failure fields differ")
    else:
        pure=any(w==total for w in weights)
        atoms=probabilities if pure else [Fraction((2**fuel*w)//total,2**fuel) for w in weights]
        bound=Fraction(0) if pure else min(Fraction(1),Fraction(len(weights)-1,2**fuel))
        require(list(map(Fraction,report["accepted_atom_probability_exact"]))==atoms
                and Fraction(report["per_draw_failure_probability_exact"])==1-sum(atoms)
                and Fraction(report["per_draw_failure_probability_bound_exact"])==bound,
                "exact bounded law or failure probability differs")


def run_cases() -> int:
    executable=ROOT/'.lake/build/bin/provenchance'
    cases=0
    with tempfile.TemporaryDirectory(prefix='categorical-tests-',dir=ROOT/'.lake') as directory:
        path=Path(directory)/'weights.txt'
        def valid(rows,words,samples=8,fuel=None):
            nonlocal cases
            path.write_text('\n'.join(rows)+'\n')
            args=[str(executable),'categorical',str(path),'--samples',str(samples),'--source-words',
                  ','.join(map(str,words)) if words else 'empty','--json']
            if fuel is not None: args+=['--fuel',str(fuel)]
            result=process(args,timeout=90,quiet=True)
            require(result.returncode==0,'categorical native execution failed: '+result.stderr)
            report=json.loads(result.stdout)
            check_report(report,rows,words,samples,fuel)
            cases+=1
            return report
        words=[0,MASK,0x0123456789abcdef,0xfedcba9876543210]*16
        for rows in [['0.1','0.2','0.7'],['1','1','1'],['1','2','3','4'],['0','1','0','2'],['0.5','0.5']]:
            valid(rows,words,32)
            for fuel in [0,1,2,7,64]: valid(rows,words,8,fuel)
        valid(['-0','1','0'],[],1000)
        valid(['0','0','2'],[],8,0)
        valid(['1','1','1'],[0]*64,1000)
        valid(['1.7976931348623157e308']*3,[0],1)
        valid(['5e-324','5e-324','5e-324'],[0],1)
        rare=[MASK]*16+[(1<<50)-1]
        rare_report=valid(['1','5e-324'],rare,1)
        require(rare_report['results']==[{'category':1,'queries':1075}],"rare subnormal path changed")
        valid(['1','5e-324'],rare,1,1074)
        valid(['1','5e-324'],rare,1,1075)
        valid(['1']*4096,[0],1)
        def invalid(rows,options,message):
            nonlocal cases
            path.write_text('\n'.join(rows)+'\n')
            result=process([str(executable),'categorical',str(path),'--source-words','empty',*options],
                           timeout=90,quiet=True)
            require(result.returncode!=0 and message in result.stderr,'categorical invalid input accepted or wrong error')
            cases+=1
        for rows in [['0','-0'],['-1','2'],['1e309','1'],['1e-400']]:
            invalid(rows,[],"categorical weights must be finite")
        invalid([],[],"dataset contains no observations")
        invalid(['1']*4097,[],"maximum")
        invalid(['1'],['--samples','0'],"--samples must be")
        invalid(['1'],['--samples','4097'],"--samples must be")
        invalid(['1'],['--fuel','4097'],"--fuel must be")
        invalid(['1'],['--samples','-1'],"requires a natural number")
        invalid(['1','1','1'],[],"replay word tape exhausted")
        # A genuinely divergent recorded path is stopped by source exhaustion.
        path.write_text('1\n1\n1\n')
        result=process([str(executable),'categorical',str(path),'--source-words',str(MASK),'--samples','1','--json'],
                       timeout=90,quiet=True)
        require(result.returncode!=0 and 'replay word tape exhausted' in result.stderr,"divergent tape was replaced or resampled")
        cases+=1
    print(f'CATEGORICAL REPLAY: {cases} exact native cases',flush=True)
    return cases


if __name__=='__main__':
    run_cases()
