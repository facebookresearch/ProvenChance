#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Source-bound native AMS execution, complete report and coverage proofs."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import json

from certify import WORK
from even_witness import json_literal
from execution import capture_native_inputs, check_native_inputs, certify_sources, write_native_record
from finite_witness import rational_literal
from formatting_witness import FormattingFacts
from sketch_tests import check_output, coefficients, row
from sr_vector_witness import header as standard_header, source
from reference import MASK
from verification import ROOT, process, require, sha256


REPORT_FIELDS = (
    "schema_version", "version", "algorithm", "observations", "rows", "key_bits", "field_modulus",
    "generator_degree", "seed_words_per_row", "accumulators", "estimate_exact", "relative_error_exact",
    "interval_lower_exact", "interval_upper_exact", "noncoverage_probability_bound_exact", "arithmetic",
    "seed_words", "seed_source", "reference_seed_law", "seed_rejection_probability_exact",
    "ensemble_bound_proved", "physical_source_law_proved",
)


def header(module: str, imports: list[str]) -> list[str]:
    return standard_header(module, ["Stochastic.Verification.StatisticalContracts", *imports])


def witness(report: dict, data: list[int], words: list[int], epsilon: Fraction,
            module: str) -> dict[str, str]:
    B = report["rows"]
    require(0 < B <= 128 and 0 < len(data) <= 64 and len(words) == 2*B,
            "AMS execution exceeds the checking profile")
    require(set(report) == set(REPORT_FIELDS), "AMS report has missing or unexpected fields")
    base_name, format_name = module+"Base", module+"Formatting"
    base = header(module, [])
    base += ["def data : AMS.NonemptyStream :=",
             "  ⟨["+", ".join(f"⟨{key},by decide⟩" for key in data)+"],by decide⟩",
             "abbrev plan : AMS.Plan :=",
             f"  ⟨{B},by decide,{rational_literal(str(epsilon))},by with_unfolding_all decide,by with_unfolding_all decide⟩",
             "def sourceWords : Array UInt64 := #["+", ".join(map(str, words))+"]",
             f"def words (i : Fin {2*B}) : UInt64 := sourceWords[i.val]'(by change i.val < {2*B}; exact i.isLt)",
             "abbrev config : CLI.Sketch.Config :=",
             f"  {{path := \"execution-input\",rows := {B},epsilon := {rational_literal(str(epsilon))},",
             "    words := some sourceWords.toList,json := true}"]
    for i in range(B):
        base += [f"def coefficients{i} : AMS.Coefficients :=",
                 "  ⟨#["+", ".join(f"⟨{value},by decide⟩" for value in coefficients(words[2*i:2*i+2]))+"],rfl⟩"]
    base += [f"def recordedKeys : Vector AMS.Coefficients {B} :=",
             "  ⟨#["+", ".join(f"coefficients{i}" for i in range(B))+"],rfl⟩",
             f"def recordedSums : Vector Int {B} :=",
             "  ⟨#["+", ".join(report['accumulators'])+"],rfl⟩",
             f"theorem observation_count_checked : data.values.length = {len(data)} := rfl"]
    sources = {base_name: source(base, module)}
    block_names = []
    for start in range(0, B, 8):
        block_name = module+"Rows"+str(len(block_names))
        block_names.append(block_name)
        block = header(module, [base_name])
        for i in range(start, min(start+8, B)):
            index = f"(⟨{i},by decide⟩ : Fin {B})"
            block += [f"theorem coefficients{i}_checked :",
                      f"    AMS.coefficients (SeededTrials.blockEquiv {B} 2 words {index}) = coefficients{i} := by",
                      "  with_unfolding_all decide",
                      f"theorem accumulator{i}_checked : (AMS.stream (AMS.keys {B} words) data.values)[{i}] =",
                      f"    ({report['accumulators'][i]} : Int) := by",
                      f"  rw [AMS.stream_row (AMS.keys {B} words) data.values {index}]",
                      "  unfold AMS.keys", "  rw [Vector.getElem_ofFn]",
                      f"  rw [coefficients{i}_checked]", "  with_unfolding_all decide"]
        sources[block_name] = source(block, module)
    assembly_name = module+"Accumulators"
    assembly = header(module, [base_name, *block_names])
    assembly += [f"theorem keys_checked : AMS.keys {B} words = recordedKeys := by",
                 f"  have h (i : Fin {B}) : (AMS.keys {B} words)[i.val] = recordedKeys[i.val] := by",
                 "    fin_cases i"]
    for i in range(B):
        assembly += ["    · rw [AMS.keys,Vector.getElem_ofFn]", f"      exact coefficients{i}_checked"]
    assembly += ["  exact Vector.ext (fun i hi => h ⟨i,hi⟩)"]
    assembly += [f"theorem sums_checked : AMS.stream (AMS.keys {B} words) data.values = recordedSums := by",
                 f"  have h (i : Fin {B}) : (AMS.stream (AMS.keys {B} words) data.values)[i.val] = recordedSums[i.val] := by",
                 "    fin_cases i"]
    assembly += [f"    · exact accumulator{i}_checked" for i in range(B)]
    assembly += ["  exact Vector.ext (fun i hi => h ⟨i,hi⟩)"]
    sources[assembly_name] = source(assembly, module)
    formatting = FormattingFacts()
    estimate = "AMS.fromAccumulators recordedSums"
    interval = f"AMS.interval ({estimate}) plan.epsilon"
    probability = "min (1 : ℚ) (2/((plan.rows : ℚ)*plan.epsilon^2))"
    fields = {
        "estimate_exact": estimate, "relative_error_exact": "plan.epsilon",
        "interval_lower_exact": f"({interval}).lower", "interval_upper_exact": f"({interval}).upper",
        "noncoverage_probability_bound_exact": probability,
    }
    names = [formatting.rational_expression("report_"+key+"_text", expression, report[key])
             for key, expression in fields.items()]
    accumulator_text = [formatting.integer(int(value)) for value in report['accumulators']]
    seed_text = [formatting.natural(int(word)) for word in report['seed_words']]
    for name, collection, projection, textual, raw, text_facts, type_name in [
            ("accumulator", "recordedSums.toList", "fun value => value", "toString", report['accumulators'], accumulator_text, "Int"),
            ("seed", "List.ofFn words", "UInt64.toNat", "fun word => toString word.toNat", report['seed_words'], seed_text, "Nat")]:
        formatting.lines += [f"theorem {name}_values_checked : ({collection}).map ({projection}) =",
                             "    (["+", ".join(raw)+f"] : List {type_name}) := by with_unfolding_all decide",
                             f"theorem {name}_text_checked : ({collection}).map ({textual}) =",
                             "    (["+", ".join(map(json.dumps, raw))+"] : List String) := by",
                             "  calc",
                             f"    _ = (({collection}).map ({projection})).map (fun value : {type_name} => toString value) := by",
                             "      rw [List.map_map]", "      rfl", "    _ = _ := by",
                             f"      rw [{name}_values_checked]",
                             "      simp only [List.map_cons,List.map_nil,"+", ".join(dict.fromkeys(text_facts))+"]"]
        names.append(name+"_text_checked")
    sources[format_name] = source(header(module, [base_name, assembly_name])+formatting.lines, module)
    actual_sums = f"AMS.stream (AMS.keys {B} words) data.values"
    actual_estimate = f"AMS.fromAccumulators ({actual_sums})"
    actual_interval = f"AMS.interval ({actual_estimate}) plan.epsilon"
    expressions = {
        "schema_version": "toJson (1 : Nat)", "version": "toJson CLI.version", "algorithm": 'toJson "ams_frequency_v1"',
        "observations": "toJson data.values.length", "rows": f"toJson ({B} : Nat)", "key_bits": "toJson (32 : Nat)",
        "field_modulus": 'toJson "x^32+x^22+x^2+x+1"', "generator_degree": "toJson (3 : Nat)",
        "seed_words_per_row": "toJson (2 : Nat)", "accumulators": f"toJson (({actual_sums}).toList.map toString)",
        "estimate_exact": f"toJson (toString ({actual_estimate}))", "relative_error_exact": "toJson (toString plan.epsilon)",
        "interval_lower_exact": f"toJson (toString ({actual_interval}).lower)",
        "interval_upper_exact": f"toJson (toString ({actual_interval}).upper)",
        "noncoverage_probability_bound_exact": f"toJson (toString ({probability}))",
        "arithmetic": 'toJson "unbounded_integer_sums_and_exact_rational_mean"',
        "seed_words": "toJson ((List.ofFn words).map (fun word => toString word.toNat))",
        "seed_source": 'toJson "explicit_word_vector"', "reference_seed_law": 'toJson "uniform_joint_uint64_vector"',
        "seed_rejection_probability_exact": 'toJson "0"', "ensemble_bound_proved": "Json.bool true",
        "physical_source_law_proved": "Json.bool false",
    }
    root = header(module, [base_name, assembly_name, format_name])
    root += ["open MeasureTheory"]
    root += ["def reported : List (String × Json) := ["+
             ", ".join("("+json.dumps(key)+", "+json_literal(report[key])+")" for key in REPORT_FIELDS)+"]",
             "theorem report_checked : CLI.Sketch.report config plan data words = reported := by",
             "  change ["+", ".join("("+json.dumps(key)+", "+expressions[key]+")" for key in REPORT_FIELDS)+"] = reported",
             "  rw [sums_checked]", "  rw ["+", ".join(names)+"]", "  with_unfolding_all rfl",
             "theorem report_json_checked : Json.mkObj (CLI.Sketch.report config plan data words) = Json.mkObj reported :=",
             "  congrArg Json.mkObj report_checked",
             "theorem ensemble_probability_checked :",
             "    CLI.Sketch.ReportGuarantee plan data "+rational_literal(report['noncoverage_probability_bound_exact'])+" :=",
             "  CLI.Sketch.report_guarantee plan data _ report_noncoverage_probability_bound_exact_text_value.symm"]
    sources[module] = source(root, module)
    return sources


def negative_witnesses(report: dict, module: str) -> dict[str, str]:
    prefix = "\n".join(header(module+"Bad", [module]))+"\nopen "+module+"\n"
    suffix = "\nend "+module+"Bad\n"
    forged = list(report['seed_words'])
    forged[-1] = str(int(forged[-1]) ^ 1)
    return {
        "altered_output": prefix+
            "theorem changed_accumulator : (AMS.stream (AMS.keys plan.rows words) data.values)[0] = "+
            f"({int(report['accumulators'][0])+1} : Int) := by\n  rw [sums_checked]\n  with_unfolding_all decide"+suffix,
        "altered_source_words": prefix+"def forgedWords : Array UInt64 := #["+", ".join(forged)+"]\n"
            "theorem changed_source : forgedWords = sourceWords := by\n  with_unfolding_all decide"+suffix,
        "altered_generator_state": prefix+
            "theorem changed_coefficient : (AMS.keys plan.rows words)[0][0].val = "+
            str(coefficients(list(map(int, report['seed_words'][:2])))[0] ^ 1)+" := by\n  rw [keys_checked]\n  with_unfolding_all decide"+suffix,
        "altered_operation_count": prefix+
            f"theorem changed_count : data.values.length = {report['observations']+1} := by\n"
            "  rw [observation_count_checked]\n  decide"+suffix,
        "altered_statistical_bound": prefix+
            "theorem changed_bound : min (1 : ℚ) (2/((plan.rows : ℚ)*plan.epsilon^2)) = "+
            rational_literal(str(Fraction(report['noncoverage_probability_bound_exact'])+1))+" := by\n"
            "  rw [report_noncoverage_probability_bound_exact_text_value]\n  with_unfolding_all decide"+suffix,
    }


def certify_sketch(input_path: Path, B: int, epsilon: Fraction, words: list[int], label: str) -> dict:
    captured = capture_native_inputs(label, input_path=input_path)
    input_hash, executable = sha256(input_path), ROOT/".lake/build/bin/provenchance"
    executable_hash = sha256(executable)
    data = [int(line.strip()) for line in input_path.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith('#')]
    require(data and all(0 <= key < 2**32 for key in data) and len(words) == 2*B, "invalid AMS witness input")
    result = process([str(executable), "sketch-f2", str(input_path), "--rows", str(B), "--epsilon", str(float(epsilon)),
                      "--seed-words", ",".join(map(str, words)), "--json"], quiet=True)
    require(result.returncode == 0 and not result.stderr, "native AMS report failed: "+result.stderr)
    report = json.loads(result.stdout)
    check_output(report, data, epsilon, words)
    require(report['accumulators'] == [str(row(words[2*i:2*i+2], data)) for i in range(B)], "AMS replay differs")
    WORK.mkdir(parents=True, exist_ok=True)
    trace = WORK/(label+".trace.json")
    trace.write_text(result.stdout)
    trace_hash = sha256(trace)
    module = "AMSExecutionProof"
    checked = certify_sources(witness(report, data, words, epsilon, module), module, label,
                              negative_witnesses(report, module))
    require(input_hash == sha256(input_path) and trace_hash == sha256(trace) and executable_hash == sha256(executable),
            "AMS input, executable or report changed during certification")
    check_native_inputs(captured, trace, trace_hash, input_path=input_path)
    record = {"protocol": "native_ams_execution_v1", "label": label, "algorithm": report['algorithm'],
              "input": captured["input_path"], "input_sha256": input_hash,
              "trace_sha256": trace_hash, "native_executable_sha256": executable_hash,
              "rows": B, "observations": len(data), "seed_words": report['seed_words'],
              "independent_input_interpretation": True, "independent_integer_operation_replay": True,
              "complete_standard_json_report_checked": True, "standard_json_fields_checked": len(REPORT_FIELDS),
              "ensemble_probability_checked": True, **checked, **captured}
    return write_native_record(record)


def release_witnesses() -> list[dict]:
    return [certify_sketch(ROOT/"examples/frequency-stream.txt",128,Fraction(1,2),list(range(256)),"ams-default"),
            certify_sketch(ROOT/"examples/frequency-stream.txt",8,Fraction(1,4),[MASK-i for i in range(16)],"ams-high-words"),
            certify_sketch(ROOT/"examples/frequency-stream.txt",4,Fraction(1,2),[0]*8,"ams-repeated-replay-words")]
