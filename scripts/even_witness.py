#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent execution certificates for the higher-order anytime CLI."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import json
import re

from binary64_reference import add, decode
from certify import WORK
from even_tests import check_output, coefficients, field_value, integer_threshold, replay
from execution import capture_native_inputs, check_native_inputs, certify_sources, write_native_record
from finite_witness import decoded_rational_expression, number_literal, rational_literal
from formatting_witness import FormattingFacts
from reference import MASK, bits
from verification import ROOT, process, require, sha256


# Field order is the report specification. The JSON parser sorts object keys;
# reconstruct this list before checking the CLI report term itself.
REPORT_FIELDS = (
    "schema_version", "version", "algorithm", "generator", "seed_words", "seed_source",
    "reference_seed_law", "ensemble_bound_proved", "physical_source_law_proved",
    "bound_applies_to_this_run",
    "seed_rejection_probability_exact", "word_count", "key_bits", "polynomial_degree",
    "independence_order", "maximal_moment", "rows", "horizon", "stop_rule",
    "precision_target_exact", "requested_error_level_exact", "epochs",
    "epoch_budget_denominator", "statistical_coefficient_exact",
    "successful_error_probability_bound_exact", "known_represented_range_exact",
    "input_conversion_allowance_exact", "residue_bias_allowance_exact", "outcome",
    "samples_used", "estimate_bits", "estimate_exact", "statistical_radius_exact",
    "numerical_allowance_exact", "radius_exact", "vacuous_interval",
    "interval_lower_exact", "interval_upper_exact",
)


def json_literal(value) -> str:
    from formatting_witness import text_expression
    if isinstance(value, str):
        return "Json.str "+text_expression(value)
    if isinstance(value, bool):
        return "Json.bool "+str(value).lower()
    if isinstance(value, int):
        return f"toJson ({value} : Nat)"
    if isinstance(value, list) and all(isinstance(item,str) for item in value):
        return "toJson (["+", ".join(map(text_expression,value))+"] : List String)"
    raise RuntimeError("unsupported higher-order report field")


def witness(report: dict, values: list[Fraction], represented: list[int], expected_words: list[int],
            moment: int, horizon: int, delta: Fraction, epsilon: Fraction, rule_text: str,
            namespace: str) -> str:
    count, mean, halted = replay(values,represented,expected_words,moment,horizon,delta,epsilon,rule_text)
    require(0 < count <= 4096 and 0 < horizon <= 4096 and len(values) <= 64
            and moment in range(4,33,2) and len(expected_words) == moment//2,
            "higher-order execution exceeds the checking profile")
    m, W, M = moment//2, len(expected_words), len(values)
    require(set(report) == set(REPORT_FIELDS), "higher-order report has unexpected or missing fields")
    coeffs, total, states = coefficients(expected_words), 0, [0]
    constant = all(word == represented[0] for word in represented)
    for i in range(count):
        index = 0 if constant else field_value(coeffs,i) % M
        total = add(total,represented[index]);states.append(total)
    bound = max(abs(decode(word)) for word in represented)
    conversion = max(abs(value-decode(word)) for value,word in zip(values,represented))
    D = horizon.bit_length()*delta.denominator//delta.numerator+1
    statistical_range = bound+conversion+Fraction(1,2**1075)
    thresholds = [statistical_range*integer_threshold(m,D,e) for e in range(horizon.bit_length())]
    rule = {"precision":f"NativeAnytime.Rule.precision {rational_literal(str(epsilon))}",
            "sign":"NativeAnytime.Rule.sign","horizon":"NativeAnytime.Rule.horizon"}[rule_text]
    lines=["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.","module",
           "import all Init.Data.Repr","import all Init.Data.Int.Repr",
           "import all Init.Data.ToString.Basic","import all Init.Data.Rat.Basic",
           "import all Init.Data.String.Defs","import all Init.Data.String.Basic",
           "import all Lean.Data.Json.FromToJson.Basic",
           "public import Stochastic.CLI.Even","public import Stochastic.Verification.CounterTrace",
           "public import Stochastic.Verification.Decimal",
           "public import Stochastic.Verification.DecimalChunks",
           "@[expose] public section","set_option maxRecDepth 8192","set_option maxHeartbeats 16000000",
           "set_option exponentiation.threshold 2048",
           f"namespace {namespace}","open Lean Stochastic","open scoped BigOperators",
           "deriving instance DecidableEq for NativeAnytime.State",
           "def inputData : Array Input.Number := #["+", ".join(number_literal({"reference":str(q),"float_bits":str(b)})
                for q,b in zip(values,represented))+"]",
           f"def data (i : Fin {M}) : Input.Number := inputData[i.val]'(by change i.val < {M}; exact i.isLt)",
           "def observations : Dataset Input.Number := ⟨inputData,by decide⟩",
           "def sourceWords : Array UInt64 := #["+", ".join(map(str,expected_words))+"]",
           f"def words (i : Fin {W}) : UInt64 := sourceWords[i.val]'(by change i.val < {W}; exact i.isLt)",
           "def reportedWords : Array UInt64 := #["+", ".join(report['seed_words'])+"]",
           "theorem source_words_checked : reportedWords = sourceWords := by decide"]
    for i,word in enumerate(represented):
        q=decode(word)
        lines += [f"theorem decode{i} : Numeric.rationalValue (Float.ofBits {word}) = some {rational_literal(str(q))} := by",
                  f"  change some {decoded_rational_expression(word)} = some {rational_literal(str(q))}"]
        lines += ["  rfl"] if q == 0 else ["  congr 1","  norm_num"]
        lines += [f"def cert{i} : Numeric.Certificate := ⟨Float.ofBits {word}, {rational_literal(str(values[i]))},",
                  f"    {rational_literal(str(q))}, decode{i}⟩"]
    lines += ["def inputValues : Array Numeric.Budget.Value := #["+
              ", ".join(f"Numeric.Budget.Value.ofCertificate cert{i}" for i in range(M))+"]",
              f"def inputValue (i : Fin {M}) : Numeric.Budget.Value :=",
              f"  inputValues[i.val]'(by change i.val < {M}; exact i.isLt)",
              "def profile : Numeric.InputProfile observations.get :=",
              f"  ⟨inputValue, {rational_literal(str(bound))}, {rational_literal(str(conversion))},",
              "    by norm_num, by norm_num, by with_unfolding_all decide,",
              "    by with_unfolding_all decide, by with_unfolding_all decide⟩",
              f"def horizon : Nat := {horizon}",f"def used : Nat := {count}",f"def m : Nat := {m}",f"def D : Nat := {D}",
              "theorem positive : 0 < observations.values.size := by decide",
              "theorem count_bound : used ≤ horizon := by decide",
              "theorem field_horizon : horizon ≤ BinaryGenerator.cardinal := by decide",
              "def plan : NativeEven.Plan profile horizon :=",
              "  ⟨by decide, field_horizon, by with_unfolding_all decide, by with_unfolding_all decide⟩",
              f"def rule : NativeAnytime.Rule := {rule}",
              f"def recordedCoefficients : Vector (Fin BinaryGenerator.cardinal) ({W}*2) :=",
              "  ⟨#["+", ".join(f"⟨{c},by decide⟩" for c in coeffs)+"],rfl⟩",
              "theorem coefficients_checked : NativeEven.coefficients words = recordedCoefficients := by",
              "  with_unfolding_all decide"]
    # Bound the proposed floor root between consecutive powers. Mathlib's
    # uniqueness theorem certifies the native Newton result without expanding
    # all of its iterations into each execution proof.
    for epoch,threshold in enumerate(thresholds):
        root = integer_threshold(m,D,epoch)-1
        radicand = f"EvenStitch.coefficient m*(FiniteStitch.horizon {epoch})^m*D"
        lines += [f"theorem root{epoch}_checked : Nat.nthRoot (2*m) ({radicand}) = {root} := by",
                  "  apply Nat.nthRoot_eq_of_le_of_lt",
                  "  · with_unfolding_all decide",
                  "  · with_unfolding_all decide",
                  f"theorem threshold{epoch}_checked :",
                  f"    EvenStitch.threshold (NativeAnytime.statRange profile) m D {epoch} = {rational_literal(str(threshold))} := by",
                  f"  rw [EvenStitch.threshold,EvenStitch.ceilRoot,root{epoch}_checked]",
                  "  with_unfolding_all decide"]
    lines += [
              "def thresholdValues : Vector ℚ (NativeAnytime.epochCount horizon) :=",
              "  ⟨#["+", ".join(rational_literal(str(t)) for t in thresholds)+"],by with_unfolding_all decide⟩",
              "theorem threshold_values_checked : Vector.ofFn",
              "    (fun e : Fin (NativeAnytime.epochCount horizon) =>",
              "      EvenStitch.threshold (NativeAnytime.statRange profile) m D e.val) = thresholdValues := by",
              "  have h : ∀ e : Fin (NativeAnytime.epochCount horizon),",
              "      (Vector.ofFn (fun j : Fin (NativeAnytime.epochCount horizon) =>",
              "        EvenStitch.threshold (NativeAnytime.statRange profile) m D j.val))[e.val] = thresholdValues[e.val] := by",
              "    intro e",
              "    rw [Vector.getElem_ofFn]",
              "    fin_cases e"]
    for epoch in range(len(thresholds)):
        lines.append(f"    · exact threshold{epoch}_checked")
    lines += ["  exact Vector.ext (fun i hi => h ⟨i,hi⟩)",
              "def traceBoundaries (e : Nat) : ℚ :=",
              "  if h : e < NativeAnytime.epochCount horizon then thresholdValues[e]",
              "    else EvenStitch.threshold (NativeAnytime.statRange profile) m D e",
              "theorem boundaries_checked : NativeEven.boundaries profile m D horizon = traceBoundaries := by",
              "  funext e",
              "  unfold NativeEven.boundaries traceBoundaries",
              "  rw [threshold_values_checked]"]
    # Keep every stored total in bounded literals. Selecting its block avoids
    # normalizing a flattened thousand-element array in each indexed proof.
    chunks = []
    for start in range(0,len(states),64):
        name = f"traceChunk{len(chunks)}"
        chunks.append(name)
        lines.append(f"def {name} : Array UInt64 := #["+
                     ", ".join(str(states[i])
                               for i in range(start,min(start+64,len(states))))+"]")
    lines += ["def traceWord (i : Fin (used+1)) : UInt64 :="]
    for position,name in enumerate(chunks):
        start=64*position;length=min(64,len(states)-start)
        if position+1 < len(chunks):
            lines.append(f"  if h{position} : i.val < {start+length} then")
            indent="    "
        else:
            indent="  "
        lines += [indent+f"{name}[i.val-{start}]'(by",
                  indent+f"  change i.val-{start} < {length}",
                  indent+f"  have hi : i.val < {count+1} := i.isLt",
                  indent+"  omega)"]
        if position+1 < len(chunks):
            lines.append("  else")
    lines += ["def state (i : Fin (used+1)) : NativeAnytime.State :=",
              "  ⟨i.val,Float.ofBits (traceWord i)⟩",
              f"def stopped : Bool := {str(halted).lower()}",
              f"theorem final_state_checked : state (Fin.last used) = ⟨{count},Float.ofBits {states[-1]}⟩ := by",
              "  with_unfolding_all rfl",
              "def localChecked (i : Fin used) : Prop :=",
              "  NativeEven.step (Residue.expand positive profile.values) (state i.castSucc)",
              "      (NativeEven.counter words (Fin.castLE (count_bound.trans field_horizon) i)) = state i.succ ∧",
              "    NativeEven.doneWithBoundaries profile (NativeEven.boundaries profile m D horizon)",
              "      rule (state i.castSucc) = false",
              "instance localCheckedDecidable (i : Fin used) : Decidable (localChecked i) := by",
              "  unfold localChecked; infer_instance"]
    # Check every transition and pre-terminal decision in bounded proof terms.
    # The assembly below proves coverage of every index, including the final
    # short block; no step is sampled or omitted.
    proof_blocks = []
    for start in range(0,count,32):
        length = min(32,count-start)
        name = f"checkedBlock{len(proof_blocks)}"
        proof_blocks.append((name,start,length))
        lines += [f"theorem {name} : ∀ j : Fin {length},",
                  f"    localChecked ⟨{start}+j.val,by have hj := j.isLt; change {start}+j.val < {count}; omega⟩ := by",
                  "  simp only [localChecked,NativeEven.counter,coefficients_checked,boundaries_checked]",
                  "  with_unfolding_all decide"]
    lines += ["theorem all_local_checked : ∀ i : Fin used, localChecked i := by",
              "  intro i",f"  have hi : i.val < {count} := i.isLt"]
    for position,(name,start,length) in enumerate(proof_blocks):
        if position+1 < len(proof_blocks):
            lines += [f"  by_cases h{position} : i.val < {start+length}","  ·"]
            indent = "    "
        else:
            indent = "  "
        lines += [indent+f"have hlocal : i.val-{start} < {length} := by omega",
                  indent+f"have h := {name} ⟨i.val-{start},hlocal⟩",
                  indent+f"have he : {start}+(i.val-{start}) = i.val := by omega",
                  indent+"simpa only [he] using h"]
    lines += [
              "theorem trace_checked : CounterTrace.check",
              "    (NativeEven.step (Residue.expand positive profile.values))",
              "    (NativeEven.doneWithBoundaries profile (NativeEven.boundaries profile m D horizon) rule)",
              "    (NativeEven.counter words) used horizon count_bound field_horizon NativeAnytime.initial state stopped = true := by",
              "  apply decide_eq_true_eq.mpr",
              "  refine ⟨?_,(fun i => (all_local_checked i).1),(fun i => (all_local_checked i).2),?_,?_⟩",
              "  · with_unfolding_all decide",
              "  · simp only [boundaries_checked]",
              "    with_unfolding_all decide",
              "  · with_unfolding_all decide",
              "theorem model_result : NativeEven.runCached plan positive m D rule words =",
              "    ⟨state (Fin.last used),used,stopped⟩ := by",
              "  exact CounterTrace.checked_sound _ _ _ used horizon count_bound field_horizon _ state stopped trace_checked",
              "theorem output_bits_checked :",
              f"    (NativeEven.runCached plan positive m D rule words).value.mean.toBits = ({report['estimate_bits']} : UInt64) := by",
              "  rw [model_result]","  with_unfolding_all rfl",
              "theorem operation_count_checked :",
              f"    (NativeEven.runCached plan positive m D rule words).steps = {report['samples_used']} := by",
              "  rw [model_result]","  with_unfolding_all decide",
              "theorem probability_constant_checked :",
              f"    (NativeAnytime.epochCount horizon : ℚ)/D = {rational_literal(report['successful_error_probability_bound_exact'])} := by",
              "  with_unfolding_all decide",
              f"theorem last_epoch_checked : used.log2 = {count.bit_length()-1} := by decide",
              "theorem statistical_radius_checked : EvenStitch.radius (NativeAnytime.statRange profile) m D used =",
              f"    {rational_literal(report['statistical_radius_exact'])} := by",
              f"  rw [EvenStitch.radius,last_epoch_checked,threshold{count.bit_length()-1}_checked]",
              "  with_unfolding_all decide",
              "theorem ensemble_probability_checked :",
              f"    (EntropyVector.seedProgram {W}).law.toMeasure.real {{source |",
              "      (NativeEven.radius profile m D (NativeEven.runCached plan positive m D rule source).value.count : ℝ) ≤",
              "        |(Numeric.IEEE.observed (NativeEven.runCached plan positive m D rule source).value.mean : ℝ)-",
              "          (rationalPopulationMean (fun j => (observations.get j).rational) : ℝ)|} ≤",
              f"      ({Fraction(report['successful_error_probability_bound_exact'])} : ℝ) := by",
              "  calc","    _ ≤ (NativeAnytime.epochCount horizon : ℝ)/D :=",
              "      NativeEven.cached_coverage plan positive m (by decide) (by decide) (by decide) D (by decide) rule",
              "    _ = _ := by norm_num [NativeAnytime.epochCount,horizon,D]",
              "abbrev config : CLI.Even.Config :=",
              f"  {{path := \"execution-input\",moment := {moment},samples := horizon,delta := {rational_literal(str(delta))},",
              f"    epsilon := {rational_literal(str(epsilon))},rule := {json.dumps(rule_text)},",
              "    words := some sourceWords.toList,json := true}",
              "def reported : List (String × Json) := ["+
                ", ".join("("+json.dumps(key)+", "+json_literal(report[key])+")" for key in REPORT_FIELDS)+"]",
              "theorem report_checked : CLI.Even.report config observations profile plan words = reported := by",
              "  have hD : FiniteStitch.confidenceBudget (NativeAnytime.epochCount horizon)",
              f"      {rational_literal(str(delta))} = D := by with_unfolding_all decide",
              "  have hrun : NativeEven.runCached plan observations.nonempty (config.moment/2)",
              "      (FiniteStitch.confidenceBudget (NativeAnytime.epochCount config.samples) config.delta)",
              "      (CLI.Even.stoppingRule config) words = ⟨state (Fin.last used),used,stopped⟩ := by",
              "    change NativeEven.runCached plan positive m",
              "      (FiniteStitch.confidenceBudget (NativeAnytime.epochCount horizon)",
              f"        {rational_literal(str(delta))}) rule words = _",
              "    rw [hD]","    exact model_result",
              "  have hstat : EvenStitch.radius (NativeAnytime.statRange profile) (config.moment/2)",
              "      (FiniteStitch.confidenceBudget (NativeAnytime.epochCount config.samples) config.delta)",
              f"      {count} = {rational_literal(report['statistical_radius_exact'])} := by",
              "    change EvenStitch.radius (NativeAnytime.statRange profile) m",
              "      (FiniteStitch.confidenceBudget (NativeAnytime.epochCount horizon)",
              f"        {rational_literal(str(delta))}) used = _",
              "    rw [hD]",
              "    exact statistical_radius_checked",
              "  dsimp only [config] at hrun hstat",
              "  dsimp only [CLI.Even.report]",
              "  simp only [hrun,final_state_checked,hstat]",
              "  with_unfolding_all rfl",
              "theorem report_json_checked : Json.mkObj (CLI.Even.report config observations profile plan words) = Json.mkObj reported :=",
              "  congrArg Json.mkObj report_checked",
              "theorem bound_application_flag_checked :",
              "    List.lookup \"bound_applies_to_this_run\" (CLI.Even.report config observations profile plan words) =",
              "      some (Json.bool false) := by",
              "  rw [report_checked]",
              "  with_unfolding_all rfl",
              "theorem vacuous_interval_flag_checked :",
              "    List.lookup \"vacuous_interval\" (CLI.Even.report config observations profile plan words) =",
              f"      some (Json.bool {str(report['vacuous_interval']).lower()}) := by",
              "  rw [report_checked]",
              "  with_unfolding_all rfl",
              f"end {namespace}"]
    # Certify standard serialization in separate declarations. Each digit
    # count is proposed here and its sufficiency is checked in Lean. Keeping
    # the rational value and text proofs separate bounds compiler memory.
    formatting = FormattingFacts()
    actual_state = f"(⟨{count},Float.ofBits {states[-1]}⟩ : NativeAnytime.State)"
    center = f"Numeric.IEEE.observed {actual_state}.mean"
    statistical = rational_literal(report["statistical_radius_exact"])
    numerical = f"NativeAnytime.numericalRadius profile {count}"
    bias = "NativeEven.biasAllowance profile"
    radius = f"({statistical}+({numerical})+({bias}))"
    budget = ("FiniteStitch.confidenceBudget (NativeAnytime.epochCount horizon) "
              +rational_literal(str(delta)))
    rational_fields = {
        "precision_target_exact": rational_literal(str(epsilon)),
        "requested_error_level_exact": rational_literal(str(delta)),
        "successful_error_probability_bound_exact": f"((NativeAnytime.epochCount horizon : ℚ)/({budget}))",
        "known_represented_range_exact": "profile.range",
        "input_conversion_allowance_exact": "profile.conversion",
        "residue_bias_allowance_exact": bias,
        "estimate_exact": center,
        "statistical_radius_exact": statistical,
        "numerical_allowance_exact": numerical,
        "radius_exact": radius,
        "interval_lower_exact": f"({center})-{radius}",
        "interval_upper_exact": f"({center})+{radius}",
    }
    natural_fields = {
        "epoch_budget_denominator": budget,
        "statistical_coefficient_exact": f"EvenStitch.coefficient ({moment}/2)",
        "estimate_bits": f"{actual_state}.mean.toBits.toNat",
    }
    serialized = [formatting.rational_expression("report_"+key+"_text", expression, report[key])
                  for key,expression in rational_fields.items()]
    serialized += [formatting.natural_expression("report_"+key+"_text", expression, report[key])
                   for key,expression in natural_fields.items()]
    seed_text_facts = [formatting.natural(int(word)) for word in report["seed_words"]]
    formatting.lines += ["theorem report_seed_word_values : (List.ofFn words).map UInt64.toNat =",
                         "    ["+", ".join(report["seed_words"])+"] := by",
                         "  with_unfolding_all decide",
                         "theorem report_seed_words_text :",
                         "    (List.ofFn words).map (fun word => toString word.toNat) =",
                         "      "+"["+", ".join(json.dumps(word) for word in report["seed_words"])+"] := by",
                         "  calc",
                         "    _ = ((List.ofFn words).map UInt64.toNat).map (fun n : Nat => toString n) := by",
                         "      rw [List.map_map]",
                         "      rfl",
                         "    _ = _ := by",
                         "      rw [report_seed_word_values]",
                         "      simp only [List.map_cons,List.map_nil,"+", ".join(dict.fromkeys(seed_text_facts))+"]"]
    serialized.append("report_seed_words_text")
    formatting.lines += [
        "theorem report_vacuous_interval_decision :",
        f"    decide (profile.range ≤ {radius}) = {str(report['vacuous_interval']).lower()} := by",
        "  with_unfolding_all decide",
    ]
    serialized.append("report_vacuous_interval_decision")
    insertion = lines.index("theorem report_checked : CLI.Even.report config observations profile plan words = reported := by")
    lines[insertion:insertion] = formatting.lines
    insertion = lines.index("  simp only [hrun,final_state_checked,hstat]")+1
    lines[insertion:insertion] = ["  simp only ["+", ".join(serialized)+"]"]
    return "\n".join(lines)+"\n"


def split_witness(source: str, module: str) -> dict[str, str]:
    """Keep the entire trace, with a separate checked module for each proof block."""
    lines = source.splitlines()
    namespace = next(i for i, line in enumerate(lines) if line == f"namespace {module}")
    blocks = [(i, match.group(1)) for i, line in enumerate(lines)
              if (match := re.match(r"^theorem (checkedBlock[0-9]+)\b", line))]
    assembly = next(i for i, line in enumerate(lines) if line.startswith("theorem all_local_checked :"))
    require(blocks and blocks[-1][0] < assembly, "missing complete even-moment trace blocks")
    foundation = module + "Foundation"
    base = module + "Base"
    trace_data = next(i for i, line in enumerate(lines) if line.startswith("def traceChunk0 :"))
    require(trace_data < blocks[0][0], "missing complete even-moment trace data")
    sources = {foundation: "\n".join(lines[:trace_data]) + f"\nend {module}\n"}

    def header(imports: list[str]) -> str:
        prefix = "\n".join(lines[:namespace]) + "\n"
        prefix = prefix.replace("@[expose] public section",
                                "\n".join("public import " + name for name in imports) +
                                "\n@[expose] public section", 1)
        return prefix + f"namespace {module}\nopen Lean Stochastic\nopen scoped BigOperators\n"

    sources[base] = header([foundation]) + "\n".join(lines[trace_data:blocks[0][0]]) + f"\nend {module}\n"
    helpers = []
    for position, (start, _) in enumerate(blocks):
        end = blocks[position + 1][0] if position + 1 < len(blocks) else assembly
        name = module + "Block" + str(position)
        helpers.append(name)
        sources[name] = header([base]) + "\n".join(lines[start:end]) + f"\nend {module}\n"
    sources[module] = header([base, *helpers]) + "\n".join(lines[assembly:]) + "\n"
    return sources


def negative_witnesses(report: dict, module: str) -> dict[str, str]:
    """Reject changed claims about the positively checked actual execution.

    Importing its proof avoids recalculating all trace blocks for each control.
    Each target still states a false output/source/count/exact-bound claim.
    """
    prefix = ("-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.\nmodule\npublic import " + module +
              "\n@[expose] public section\nset_option maxRecDepth 8192\n" +
              "set_option maxHeartbeats 16000000\nset_option exponentiation.threshold 2048\n" +
              f"namespace {module}Bad\nopen Lean Stochastic {module}\n")
    suffix = f"\nend {module}Bad\n"
    words = list(report["seed_words"])
    words[-1] = str(int(words[-1]) ^ 1)
    return {
        "altered_output": prefix +
            "theorem changed_output : (NativeEven.runCached plan positive m D rule words).value.mean.toBits = " +
            f"({int(report['estimate_bits']) ^ 1} : UInt64) := by\n  rw [output_bits_checked]\n  decide" + suffix,
        "altered_source_words": prefix +
            "def forgedWords : Array UInt64 := #[" + ", ".join(words) + "]\n" +
            "theorem changed_source : forgedWords = sourceWords := by\n  with_unfolding_all decide" + suffix,
        "altered_operation_count": prefix +
            "theorem changed_count : (NativeEven.runCached plan positive m D rule words).steps = " +
            f"{report['samples_used'] + 1} := by\n  rw [operation_count_checked]\n  decide" + suffix,
        "altered_statistical_bound": prefix +
            "theorem changed_exact_bound : (NativeAnytime.epochCount horizon : ℚ)/D = " +
            rational_literal(str(Fraction(report['successful_error_probability_bound_exact']) + 1)) +
            " := by\n  rw [probability_constant_checked]\n  with_unfolding_all decide" + suffix,
        "altered_bound_application_flag": prefix +
            "theorem changed_bound_application_flag :\n" +
            "    List.lookup \"bound_applies_to_this_run\" (CLI.Even.report config observations profile plan words) =\n" +
            "      some (Json.bool true) := by\n" +
            "  rw [bound_application_flag_checked]\n" +
            "  simp only [Option.some.injEq, Json.bool.injEq]\n  decide" + suffix,
        "altered_vacuous_interval_flag": prefix +
            "theorem changed_vacuous_interval_flag :\n" +
            "    List.lookup \"vacuous_interval\" (CLI.Even.report config observations profile plan words) =\n" +
            f"      some (Json.bool {str(not report['vacuous_interval']).lower()}) := by\n" +
            "  rw [vacuous_interval_flag_checked]\n" +
            "  simp only [Option.some.injEq, Json.bool.injEq]\n  decide" + suffix,
    }


def certify_even(input_path: Path, moment: int, horizon: int, delta: Fraction, epsilon: Fraction,
                 rule: str, words: list[int], label: str) -> dict:
    captured = capture_native_inputs(label, input_path=input_path)
    text = [line.strip() for line in input_path.read_text().splitlines() if line.strip() and not line.lstrip().startswith('#')]
    values = list(map(Fraction,text));represented = [bits(float(value)) for value in text]
    args=[str(ROOT/".lake/build/bin/provenchance"),"anytime-even",str(input_path),"--moment",str(moment),
          "--samples",str(horizon),"--delta",str(float(delta)),"--epsilon",str(float(epsilon)),
          "--stop-rule",rule,"--seed-words",",".join(map(str,words)),"--json"]
    result=process(args,quiet=True)
    require(result.returncode == 0,f"higher-order execution failed: {result.stderr}")
    report=json.loads(result.stdout)
    check_output(report,values,represented,moment,horizon,delta,epsilon,rule,words)
    WORK.mkdir(parents=True,exist_ok=True)
    trace=WORK/f"{label}.trace.json";trace.write_text(result.stdout)
    trace_hash = sha256(trace)
    module="EvenExecutionProof"
    sources = split_witness(witness(report,values,represented,words,moment,horizon,delta,epsilon,rule,module),module)
    certified=certify_sources(sources,module,label,negative_witnesses(report,module))
    check_native_inputs(captured, trace, trace_hash, input_path=input_path)
    record={"protocol":"native_even_anytime_execution_v1","algorithm":report['algorithm'],
            "label":label,"input":captured["input_path"],"input_sha256":captured["input_sha256"],
            "independent_input_interpretation":True,"independent_ieee_operation_replay":True,
            "input_rationals":list(map(str,values)),"input_float_bits":list(map(str,represented)),
            "trace_sha256":trace_hash,"maximal_moment":moment,"horizon":horizon,
            "samples_used":report['samples_used'],"seed_words":report['seed_words'],
            "outcome":report['outcome'],"complete_standard_json_report_checked":True,
            "standard_json_fields_checked":len(REPORT_FIELDS),
            "bound_application_flag_checked":True,"vacuous_interval_flag_checked":True,
            **certified,**captured}
    return write_native_record(record)


def release_witnesses() -> list[dict]:
    return [certify_even(ROOT/'examples/observations.txt',6,1000,Fraction(1,20),Fraction(1,4),
                         'precision',[0,1,2],'even-default'),
            certify_even(ROOT/'examples/two-observations.txt',32,17,Fraction(1,8),Fraction(1,4),
                         'horizon',[MASK-i for i in range(16)],'even-order32'),
            certify_even(ROOT/'examples/observations.txt',6,1000,Fraction(1,20),Fraction(10**6),
                         'precision',[17,19,23],'even-early-stop')]
