#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Source-bound complete native categorical/buffered-batch certificates."""
from __future__ import annotations

from fractions import Fraction
import json
import re

from categorical_tests import check_report, input_weights
from certify import WORK
from execution import capture_native_inputs, check_native_inputs, certify_sources, write_native_record
from finite_witness import decoded_rational_expression, rational_literal
from formatting_witness import FormattingFacts, text_expression
from sr_vector_witness import header as standard_header, source
from verification import ROOT, process, require, sha256, source_fingerprint

REPORT_FIELDS=(
    "schema_version","version","algorithm","source_protocol","source_mode","reference_source_law",
    "physical_source_law_proved","sampler_law_proved","termination_model","unbounded_entropy_contract",
    "input_float_bits","integer_weights","integer_total","target_probability_exact","query_budget",
    "accepted_atom_probability_exact","per_draw_failure_probability_bound_exact",
    "per_draw_failure_probability_exact","source_words","samples_requested","accepted","fuel_exhaustions",
    "consumed_bits","consumed_words","results","buffer")


def header(module: str, imports: list[str]) -> list[str]:
    lines=standard_header(module,["Stochastic.Verification.CategoricalBuffer","Stochastic.Sampling.CategoricalChunk",*imports])
    lines.insert(2,"import all Init.Data.List.Sort.Basic")
    return lines+[
        "open Stochastic.CategoricalDigits"]


def category(value: int|None, M: int) -> str:
    return f"(none : Option (Fin {M}))" if value is None else f"(some ⟨{value},by decide⟩ : Option (Fin {M}))"


def json_literal(value) -> str:
    if value is None: return "Json.null"
    if isinstance(value,bool): return "Json.bool "+str(value).lower()
    if isinstance(value,int): return f"toJson ({value} : Nat)"
    if isinstance(value,str): return "Json.str "+text_expression(value)
    if isinstance(value,list): return "Json.arr #["+", ".join(map(json_literal,value))+"]"
    if isinstance(value,dict):
        # JSON object order is immaterial; use the report's insertion order
        # to represent its internal TreeMap without assuming canonical trees.
        keys=('word_bits','offset','requests') if set(value)=={'word_bits','offset','requests'} else value.keys()
        return "Json.mkObj ["+", ".join("("+json.dumps(k)+", "+json_literal(value[k])+")" for k in keys)+"]"
    raise RuntimeError("unsupported categorical JSON value")


def report_expressions(report: dict) -> dict[str,str]:
    fuel=report['query_budget']
    expressions={key:json_literal(report[key]) for key in REPORT_FIELDS[:10]}
    expressions.update({
        'input_float_bits':'toJson (raw.toArray.map (fun x => toString x.toBits.toNat))',
        'integer_weights':'toJson ((Vector.ofFn data.weights).toArray.map toString)',
        'integer_total':'toJson (toString data.denominator)',
        'target_probability_exact':'toJson ((Vector.ofFn (CLI.Categorical.probability data)).toArray.map toString)',
        'query_budget':'toJson config.fuel',
        'accepted_atom_probability_exact':('Json.null' if fuel is None else
            f'toJson (some ((Vector.ofFn (CLI.Categorical.boundedAtom data {fuel})).toArray.map toString))'),
        'per_draw_failure_probability_bound_exact':('Json.null' if fuel is None else
            f'toJson (some (toString (CLI.Categorical.failureBound data {fuel})))'),
        'per_draw_failure_probability_exact':('Json.null' if fuel is None else
            f'toJson (some (toString (CLI.Categorical.exactFailure data {fuel})))'),
        'source_words':'toJson (config.words.map (fun words => words.map (fun word => toString word.toNat)))',
        'samples_requested':'toJson config.samples',
        'accepted':'toJson summary.accepted',
        'fuel_exhaustions':'toJson summary.exhausted',
        'consumed_bits':'toJson summary.queries',
        'consumed_words':'toJson summary.buffer.requests',
        'results':'toJson (summary.samples.map CLI.Categorical.sampleJson)',
        'buffer':'Json.mkObj [("word_bits",toJson (toString summary.buffer.word.toNat)), '
            '("offset",toJson summary.buffer.offset.val),("requests",toJson summary.buffer.requests)]'})
    require(set(expressions)==set(REPORT_FIELDS),'categorical report expression coverage changed')
    return expressions


def witness(report: dict, rows: list[str], words: list[int], module: str) -> dict[str,str]:
    M=len(rows); N=report['samples_requested']; fuel=report['query_budget']
    require(0<M<=64 and 0<N<=1000 and len(words)<=255 and set(report)==set(REPORT_FIELDS),
            "categorical witness exceeds its checking profile or report changed")
    _,weights,total=input_weights(rows)
    exact=[Fraction(float(row)) for row in rows]
    outputs=report['results']; positions=[0]; accepted=[0]
    for item in outputs:
        positions.append(positions[-1]+item['queries'])
        accepted.append(accepted[-1]+(item['category'] is not None))
    require(positions[-1]==report['consumed_bits'] and positions[-1]<=64*len(words),
            "categorical consumed prefix is unavailable")
    option_fuel="none" if fuel is None else f"some {fuel}"
    base_name,format_name,assembly_name=module+'Base',module+'Formatting',module+'Assembly'
    base=header(module,[])
    for i,(word,q) in enumerate(zip(map(int,report['input_float_bits']),exact)):
        base += [f"theorem decode{i} : Numeric.rationalValue (Float.ofBits {word}) = some {rational_literal(str(q))} := by",
                 f"  change some {decoded_rational_expression(word)} = some {rational_literal(str(q))}"]
        base += ["  rfl"] if q==0 else ["  norm_num"]
    base += [f"def raw : Vector Float {M} := ⟨#["+", ".join("Float.ofBits "+w for w in report['input_float_bits'])+"],rfl⟩",
             f"def rationalValues : Vector ℚ {M} := ⟨#["+", ".join(rational_literal(str(q)) for q in exact)+"],rfl⟩",
             "def prepared : FloatWeights raw where",
             "  rational := ⟨rationalValues,by with_unfolding_all decide,by with_unfolding_all decide⟩",
             "  decoded := by",
             "    intro i","    fin_cases i"]
    base += [f"    · exact decode{i}" for i in range(M)]
    base += ["theorem preparation_checked : FloatWeights.prepare raw=some prepared := prepared.prepare_eq_some",
             f"def data : Weights {M} := prepared.rational.cachedNormalized",
             f"def recordedWeights : Vector Nat {M} := ⟨#["+", ".join(map(str,weights))+"],rfl⟩",
             "theorem weights_checked : Vector.ofFn data.weights=recordedWeights := by with_unfolding_all decide",
             f"theorem total_checked : data.denominator={total} := by with_unfolding_all decide",
             "def sourceWords : Array UInt64 := #["+", ".join(map(str,words))+"]",
             "def wordSource (index : Nat) : UInt64 := sourceWords[index]?.getD 0",
             "theorem source_agrees : ∀ j : Fin sourceWords.size, wordSource j.val=sourceWords[j.val] := by",
             "  intro j","  simp only [wordSource,Array.getElem?_eq_getElem j.isLt,Option.getD_some]",
             "def config : CLI.Categorical.Config where",
             "  path := \"execution-input\"",
             f"  samples := {N}",f"  fuel := {option_fuel}",
             "  words := some sourceWords.toList","  json := true"]
    for start in range(0,N,32):
        base += [f"def drawOutputChunk{start} : Array (Option (Fin {M}) × Nat) := #["+
            ", ".join(f"({category(item['category'],M)},{item['queries']})" for item in outputs[start:start+32])+"]"]
    for label,items,type_name,render in [
            ('output',outputs,f"Option (Fin {M}) × Nat",lambda x:f"({category(x['category'],M)},{x['queries']})"),
            ('position',positions,'Nat',str)]:
        chunks=[]
        for start in range(0,len(items),64):
            name=f"{label}Chunk{len(chunks)}"; chunks.append((start,min(64,len(items)-start),name))
            if label=='output':
                draw_chunks=[f'drawOutputChunk{j}' for j in range(start,min(start+64,len(items)),32)]
                base += [f"def {name} : Array ({type_name}) := "+" ++ ".join(draw_chunks)]
            else:
                base += [f"def {name} : Array ({type_name}) := #["+", ".join(map(render,items[start:start+64]))+"]"]
        base += [f"def {label}At (index : Nat) : {type_name} :="]
        for start,length,name in chunks:
            base += [f"  if index < {start+length} then {name}[index-{start}]?.getD "+
                     (f"(none,0)" if label=='output' else '0')+" else"]
        base += ["  "+("(none,0)" if label=='output' else '0')]
        if label=='output':
            base += [f"def recorded : Samples {M} := {{outputs := "+" ++ ".join(name for _,_,name in chunks)+
                     f",queries := {positions[-1]},accepted := {report['accepted']},exhausted := {report['fuel_exhaustions']}}}"]
    for start in range(0,N,32):
        end=min(start+32,N)
        base += [f"def delta{start} : Samples {M} := {{outputs := drawOutputChunk{start},"+
                 f"queries := {positions[end]-positions[start]},accepted := {accepted[end]-accepted[start]},"+
                 f"exhausted := {end-start-(accepted[end]-accepted[start])}}}"]
    base += ["def samples0 : Samples "+str(M)+" := {}"]
    for end in range(32,N,32):
        base += [f"def samples{end} : Samples {M} := {{outputs := "+
                 " ++ ".join(f'drawOutputChunk{j}' for j in range(0,end,32))+
                 f",queries := {positions[end]},accepted := {accepted[end]},exhausted := {end-accepted[end]}}}"]
    base += [f"def samples{N} : Samples {M} := recorded",
             "def stateAt (index : Nat) : BitProgram.Buffer × Nat := BitProgram.tapeState wordSource (positionAt index)",
             "def observedBuffer : BitProgram.Buffer := ⟨"+report['buffer']['word_bits']+",⟨"+
             str(report['buffer']['offset'])+",by decide⟩,"+str(report['buffer']['requests'])+"⟩",
             f"theorem final_state_checked : stateAt {N}=(observedBuffer,{report['consumed_words']}) := by",
             "  with_unfolding_all decide",
             f"def summary : CLI.Categorical.Summary {M} where",
             "  samples := recorded.outputs.map (fun result => ⟨result.1,result.2⟩)",
             "  buffer := observedBuffer","  queries := recorded.queries",
             "  accepted := recorded.accepted","  exhausted := recorded.exhausted"]
    sources={base_name:source(base,module)}
    blocks=[]
    for start in range(0,N,32):
        block_name=module+'Draws'+str(len(blocks));blocks.append((start,min(start+32,N),block_name))
        block=header(module,[base_name])
        for i in range(start,min(start+32,N)):
            result=outputs[i]; cost=result['queries']; budget=cost if fuel is None else fuel
            prun=f"BitProgram.run (data.cachedSampler {budget}) (BitProgram.tapeBits wordSource {positions[i]} {budget})"
            block += [f"theorem prefix{i}_checked : {prun}=({category(result['category'],M)},{cost}) := by"]
            if result['category'] is not None and weights[result['category']] == total:
                block += [f"  rw [data.cachedSampler_pure_of_weight ⟨{result['category']},by decide⟩ (by with_unfolding_all decide)]",
                          "  rfl"]
            else:
                block += ["  with_unfolding_all decide"]
            block += [f"theorem draw{i}_checked : data.draw ({option_fuel}) (BitProgram.finiteTapeBit sourceWords)",
                      f"    (stateAt {i}).1 (stateAt {i}).2=some ((outputAt {i},(stateAt {i+1}).1),(stateAt {i+1}).2) := by",
                      "  with_unfolding_all",
                      "    change data.draw ("+option_fuel+") (BitProgram.finiteTapeBit sourceWords)",
                      f"      (BitProgram.tapeState wordSource {positions[i]}).1 (BitProgram.tapeState wordSource {positions[i]}).2=",
                      f"      some ((({category(result['category'],M)},{cost}),(BitProgram.tapeState wordSource {positions[i+1]}).1),",
                      f"        (BitProgram.tapeState wordSource {positions[i+1]}).2)"]
            theorem='draw_finiteTape_unbounded_of_trace' if fuel is None else 'draw_finiteTape_bounded_of_trace'
            arguments=(f"⟨{result['category']},by decide⟩" if fuel is None else category(result['category'],M))
            require(fuel is not None or result['category'] is not None,"unbounded report contains an exhausted draw")
            block += [f"  exact data.{theorem} sourceWords wordSource {positions[i]} {budget}",
                      f"    {arguments} {cost} source_agrees prefix{i}_checked (by decide)"]
        block += [f"theorem draws{start}_checked (j : Nat) (hlo : {start} ≤ j) (hhi : j < {min(start+32,N)}) :",
                  "    data.draw ("+option_fuel+") (BitProgram.finiteTapeBit sourceWords)",
                  "      (stateAt j).1 (stateAt j).2=some ((outputAt j,(stateAt (j+1)).1),(stateAt (j+1)).2) := by",
                  "  interval_cases j"]
        block += [f"  · exact draw{i}_checked" for i in range(start,min(start+32,N))]
        end=min(start+32,N)
        block += [f"theorem local_fold{start}_checked : Samples.fold outputAt {end-start} {start} {{}}=delta{start} := by",
                  "  with_unfolding_all decide",
                  f"theorem fold{start}_checked : Samples.fold outputAt {end-start} {start} samples{start}=samples{end} := by",
                  f"  rw [Samples.fold_from_empty,local_fold{start}_checked]",
                  "  simp only [Samples.append,samples"+str(start)+",samples"+str(end)+",delta"+str(start)+
                  (",recorded,"+", ".join('outputChunk'+str(i) for i in range((N+63)//64)) if end==N else "")+
                  (",Array.append_assoc" if start>32 else "")+
                  (",Array.empty_append" if start==0 else "")+
                  "]"]
        sources[block_name]=source(block,module)
    assembly=header(module,[base_name,*[name for _,_,name in blocks]])
    assembly += [f"theorem fold_tail{N}_checked : Samples.fold outputAt 0 {N} samples{N}=recorded := rfl"]
    for start,end,_ in reversed(blocks):
        assembly += [f"theorem fold_tail{start}_checked : Samples.fold outputAt {N-start} {start} samples{start}=recorded := by",
                     f"  rw [show {N-start}={end-start}+{N-end} by decide,Samples.fold_add,fold{start}_checked]",
                     f"  change Samples.fold outputAt {N-end} {end} samples{end}=recorded",
                     f"  exact fold_tail{end}_checked"]
    assembly += [f"theorem fold_checked : Samples.fold outputAt {N} 0 {{}}=recorded := fold_tail0_checked"]
    assembly += [f"theorem all_draws_checked (j : Nat) (hj : j < {N}) :",
                 "    data.draw ("+option_fuel+") (BitProgram.finiteTapeBit sourceWords)",
                 "      (stateAt j).1 (stateAt j).2=some ((outputAt j,(stateAt (j+1)).1),(stateAt (j+1)).2) := by"]
    for start,end,_ in blocks[:-1]:
        assembly += [f"  by_cases h{start} : j < {end}",f"  · exact draws{start}_checked j (by omega) h{start}"]
    assembly += [f"  exact draws{blocks[-1][0]}_checked j (by omega) hj",
                 "theorem full_execution : data.sampleMany "+str(N)+" ("+option_fuel+") (BitProgram.finiteTapeBit sourceWords) {} 0=",
                 "    some ((recorded,observedBuffer),"+str(report['consumed_words'])+") := by",
                 "  have h := data.sampleLoop_stateT2_of_trace ("+option_fuel+") (BitProgram.finiteTapeBit sourceWords)",
                 "    outputAt stateAt "+str(N)+" 0 {} (by intro j hj; simpa only [Nat.zero_add] using all_draws_checked j hj)",
                 "  rw [fold_checked,final_state_checked] at h","  exact h"]
    sources[assembly_name]=source(assembly,module)
    formatting=FormattingFacts();rewrites=[]
    rewrites += [formatting.natural_expression('total_text_checked','data.denominator',report['integer_total'])]
    def vector_text(label,expression,raws,kind):
        literals=[rational_literal(raw) if kind=='ℚ' else raw for raw in raws]
        facts=[formatting.rational(raw) if kind=='ℚ' else formatting.natural(int(raw)) for raw in raws]
        formatting.lines += [f"theorem {label}_values_checked : {expression} =",
            f"    (⟨#["+", ".join(literals)+f"],rfl⟩ : Vector {kind} {M}) := by with_unfolding_all decide",
            f"theorem {label}_text_checked : ({expression}).toArray.map toString=#["+
            ", ".join(map(text_expression,raws))+"] := by",
            f"  rw [{label}_values_checked]","  apply Array.toList_inj.mp",
            "  rw [Array.toList_map]",
            "  change (["+", ".join(literals)+f"] : List {kind}).map toString=["+
            ", ".join(map(text_expression,raws))+"]",
            "  simp only [List.map_cons,List.map_nil,"+", ".join(dict.fromkeys(facts))+"]"]
        rewrites.append(label+'_text_checked')
    vector_text('weight','Vector.ofFn data.weights',report['integer_weights'],'Nat')
    vector_text('probability','Vector.ofFn (CLI.Categorical.probability data)',report['target_probability_exact'],'ℚ')
    if fuel is not None:
        vector_text('atom',f'Vector.ofFn (CLI.Categorical.boundedAtom data {fuel})',report['accepted_atom_probability_exact'],'ℚ')
        rewrites += [formatting.rational_expression('failure_bound_text_checked',f'CLI.Categorical.failureBound data {fuel}',report['per_draw_failure_probability_bound_exact']),
                     formatting.rational_expression('failure_text_checked',f'CLI.Categorical.exactFailure data {fuel}',report['per_draw_failure_probability_exact'])]
    json_chunks=[]
    for start in range(0,N,64):
        index=len(json_chunks);name=f'resultJsonChunk{index}';json_chunks.append(name)
        formatting.lines += [f'def {name} : Array Json := #['+
            ', '.join(json_literal(item) for item in outputs[start:start+64])+']',
            f'theorem {name}_checked : outputChunk{index}.map (fun result =>',
            f'    CLI.Categorical.sampleJson (⟨result.1,result.2⟩ : CLI.Categorical.Sample {M}))={name} := by',
            '  with_unfolding_all rfl']
    formatting.lines += ['def resultJson : Array Json := '+' ++ '.join(json_chunks),
        'theorem results_json_checked : toJson (summary.samples.map CLI.Categorical.sampleJson)=Json.arr resultJson := by',
        '  change Json.arr (((recorded.outputs.map (fun result =>',
        f'    (⟨result.1,result.2⟩ : CLI.Categorical.Sample {M}))).map CLI.Categorical.sampleJson).map id)=_',
        '  rw [Array.map_id,Array.map_map]',
        '  change Json.arr (('+' ++ '.join(f'outputChunk{i}' for i in range(len(json_chunks)))+').map',
        f'    (fun result => CLI.Categorical.sampleJson (⟨result.1,result.2⟩ : CLI.Categorical.Sample {M})))=Json.arr resultJson',
        '  simp only ['+', '.join((['Array.map_append'] if len(json_chunks)>1 else [])+
                                 [name+'_checked' for name in json_chunks])+']',
        '  rfl']
    rewrites.append('results_json_checked')
    sources[format_name]=source(header(module,[base_name])+formatting.lines,module)
    root=header(module,[base_name,assembly_name,format_name])
    expressions=report_expressions(report)
    root += ["def reported : List (String × Json) := ["+
             ", ".join("("+json.dumps(key)+", "+('Json.arr resultJson' if key=='results' else json_literal(report[key]))+")" for key in REPORT_FIELDS)+"]",
             "theorem report_checked : CLI.Categorical.report config prepared summary=reported := by",
             "  dsimp only [CLI.Categorical.report]",
             "  change ["+", ".join("("+json.dumps(key)+", "+expressions[key]+")" for key in REPORT_FIELDS)+"] = reported",
             "  rw ["+", ".join(rewrites)+"]",
             "  with_unfolding_all rfl",
             "theorem report_json_checked : Json.mkObj (CLI.Categorical.report config prepared summary)=Json.mkObj reported :=",
             "  congrArg Json.mkObj report_checked",
             "theorem normalized_law_checked (i : Fin "+str(M)+") :",
             "    FairBitStream.measure {bits | (data.streamExecution bits).map (fun result => result.1.1)=some i}=",
             "      ENNReal.ofReal (Numeric.IEEE.real raw[i.val]/(∑ j : Fin "+str(M)+",Numeric.IEEE.real raw[j.val])) :=",
             "  CLI.Categorical.cached_native_law prepared i"]
    if fuel is not None:
        root += [f"theorem failure_probability_checked : ((BitProgram.program (data.cachedSampler {fuel})).law none).toReal=",
                 "    ("+rational_literal(report['per_draw_failure_probability_exact'])+" : ℝ) := by",
                 "  rw [CLI.Categorical.exactFailure_correct,failure_text_checked_value]"]
    sources[module]=source(root,module)
    return sources


def negatives(report: dict,module: str) -> dict[str,str]:
    M=len(report['input_float_bits']);N=report['samples_requested'];fuel=report['query_budget']
    option_fuel='none' if fuel is None else f'some {fuel}'
    actual=f'data.sampleMany {N} ({option_fuel}) (BitProgram.finiteTapeBit sourceWords) {{}} 0'
    prefix='\n'.join(header(module+'Bad',[module]))+'\nopen '+module+'\n'
    suffix='\nend '+module+'Bad\n'
    old=report['results'][0]['category'];forged_category=0 if old is None else (old+1)%M
    require(old is None or forged_category!=old,"negative output needs two possible labels")
    forged_words=list(map(int,report['source_words']));forged_words=forged_words[:-1]+[forged_words[-1]^1] if forged_words else [1]
    bound=(f'CLI.Categorical.failureBound data {fuel}' if fuel is not None else
           'CLI.Categorical.probability data ⟨0,by decide⟩')
    value=(Fraction(report['per_draw_failure_probability_bound_exact']) if fuel is not None else
           Fraction(report['target_probability_exact'][0]))
    return {
        'altered_output':prefix+f'theorem changed_output : ({actual}).map (fun result => result.1.1.outputs[0]?.map Prod.fst)=\n'+
            f'    some (some {category(forged_category,M)}) := by\n  rw [full_execution]\n  with_unfolding_all decide'+suffix,
        'altered_source_words':prefix+'def forgedWords : Array UInt64 := #['+', '.join(map(str,forged_words))+']\n'+
            'theorem changed_words : forgedWords=sourceWords := by with_unfolding_all decide'+suffix,
        'altered_query_cost':prefix+f'theorem changed_cost : ({actual}).map (fun result => result.1.1.queries)=some '+
            str(report['consumed_bits']+1)+' := by\n  rw [full_execution]\n  with_unfolding_all decide'+suffix,
        'altered_generator_state':prefix+f'theorem changed_buffer : ({actual}).map (fun result => result.1.2.offset.val)=some '+
            str(report['buffer']['offset']%64+1)+' := by\n  rw [full_execution]\n  with_unfolding_all decide'+suffix,
        'altered_statistical_bound':prefix+'theorem changed_probability : '+bound+'='+rational_literal(str(value+1))+
            ' := by\n  with_unfolding_all decide'+suffix}


def certify_categorical(rows: list[str], words: list[int], samples: int, fuel: int|None,label: str) -> dict:
    WORK.mkdir(parents=True,exist_ok=True)
    require(bool(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*',label)),
            'invalid categorical execution evidence label')
    sources_before=source_fingerprint()
    path=WORK/(label+'.input.txt')
    require(not path.is_symlink(),'categorical input must not be a symlink')
    path.write_text('\n'.join(rows)+'\n');input_hash=sha256(path)
    captured=capture_native_inputs(label,input_path=path)
    executable=ROOT/'.lake/build/bin/provenchance';before=sha256(executable)
    args=[str(executable),'categorical',str(path),'--samples',str(samples),'--source-words',
          ','.join(map(str,words)) if words else 'empty','--json']
    if fuel is not None:args += ['--fuel',str(fuel)]
    result=process(args,timeout=120,quiet=True)
    require(result.returncode==0,'categorical native fixture failed: '+result.stderr)
    report=json.loads(result.stdout);check_report(report,rows,words,samples,fuel)
    trace=WORK/(label+'.trace.json')
    require(not trace.is_symlink(),'categorical trace must not be a symlink')
    trace.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n');trace_hash=sha256(trace)
    module='CategoricalExecution_'+label.replace('-','_')
    certificate=certify_sources(witness(report,rows,words,module),module,label,negatives(report,module))
    require(before==sha256(executable) and input_hash==sha256(path) and trace_hash==sha256(trace)
            and sources_before==source_fingerprint(),
            'categorical source, input, executable or native trace changed during certification')
    check_native_inputs(captured,trace,trace_hash,input_path=path)
    record={'label':label,'protocol':'categorical_binary64_ddg_v1','algorithm':report['algorithm'],
            'samples':samples,'input_sha256':input_hash,'input_path':path.relative_to(ROOT).as_posix(),
            'native_executable_sha256':before,'trace_sha256':trace_hash,
            'source_fingerprint':sources_before,
            'complete_report_checked':True,'independent_input_interpretation':True,
            'preparation_checked':True,'normalized_sampler_law_checked':True,
            'actual_buffered_batch_checked':True,'report_fields_checked':len(REPORT_FIELDS),
            'queries':report['consumed_bits'],'accepted':report['accepted'],
            'fuel_exhaustions':report['fuel_exhaustions'],'input_float_bits':report['input_float_bits'],
            'source_words':report['source_words'],'query_budget':fuel,**certificate,**captured}
    return write_native_record(record)


def release_witnesses() -> list[dict]:
    mask=(1<<64)-1
    return [certify_categorical(['0.1','0.2','0.7'],[0,mask,0x0123456789abcdef,0xfedcba9876543210]*32,1000,None,'categorical-default-1000'),
            certify_categorical(['1','5e-324'],[mask]*16+[(1<<50)-1],1,None,'categorical-subnormal-1075'),
            certify_categorical(['-0','1','0'],[],1000,None,'categorical-deterministic-empty-source'),
            certify_categorical(['1','1','1'],[0]*64,1000,1,'categorical-all-exhausted')]


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--small',action='store_true')
    args=parser.parse_args()
    if args.small:certify_categorical(['1','1','1'],[0],8,None,'categorical-small-proof')
    else:release_witnesses()
