#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Source-bound certificates for the executed fixed-vector SR application.

The Python reference proposes encodings, exact report fields and decimal
digits. Lean checks preparation, the actual GF32/native Float execution,
every standard JSON field, and the reported complete-key probability bound.
Every generated helper is an ownership root in both export comparisons and
both independent kernels. No native_decide certificates are used.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import json

from certify import WORK
from binary64_reference import decode
from even_tests import coefficients
from even_witness import json_literal
from execution import capture_native_inputs, check_native_inputs, certify_sources, write_native_record
from finite_witness import rational_literal
from formatting_witness import FormattingFacts, text_expression
from reference import MASK
from sr_vector_tests import check_output
from verification import ROOT, process, require, sha256


REPORT_FIELDS = (
    "schema_version", "version", "algorithm", "target_format", "rows", "maximal_moment",
    "independence_order", "key_bits", "seed_words", "seed_source", "reference_seed_law",
    "ensemble_bound_proved", "physical_source_law_proved", "seed_rejection_probability_exact",
    "rounding_failure_probability_exact", "rounding_implementation", "error_observation",
    "generator_coefficients", "sample_words", "input_exact", "weights_exact", "output_bits",
    "output_exact", "magnitude_lower_bits", "magnitude_upper_bits", "endpoint_gaps_exact",
    "ideal_magnitude_upper_probabilities_exact", "executed_magnitude_upper_probabilities_exact",
    "coordinate_drift_exact", "weighted_error_exact", "weighted_error_mean_exact",
    "finite_word_drift_allowance_exact", "squared_gap_energy_exact",
    "centered_even_moment_upper_bound_exact", "requested_threshold_exact", "error_threshold_exact",
    "error_probability_upper_bound_exact", "threshold_exceeded",
)


def header(module: str, imports: list[str]) -> list[str]:
    return ["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.", "module",
            "import all Init.Data.Repr", "import all Init.Data.Int.Repr",
            "import all Init.Data.ToString.Basic", "import all Init.Data.Rat.Basic",
            "import all Init.Data.String.Defs", "import all Init.Data.String.Basic",
            "import all Init.Data.Vector.Basic",
            "import all Lean.Data.Json.FromToJson.Basic",
            "public import Stochastic.CLI.SRVector", "public import Stochastic.Verification.Decimal",
            "public import Stochastic.Verification.DecimalChunks",
            *["public import "+name for name in imports], "@[expose] public section",
            "set_option maxRecDepth 8192", "set_option maxHeartbeats 16000000",
            "set_option exponentiation.threshold 2048", "namespace "+module,
            "open Lean Stochastic", "open FloatLib.Floats.Formats.BinaryInterchange",
            "open scoped BigOperators"]


def source(lines: list[str], module: str) -> str:
    return "\n".join([*lines, "end "+module, ""])


def witness(report: dict, values: list[Fraction], weights: list[Fraction], words: list[int],
            moment: int, threshold: Fraction, module: str) -> dict[str, str]:
    N, W = len(values), len(words)
    require(0 < N <= 64 and N == len(weights) and moment in range(4, 33, 2) and W == moment//2,
            "fixed-vector witness exceeds its checking profile")
    require(set(report) == set(REPORT_FIELDS), "fixed-vector report has missing or unexpected fields")
    base_name, format_name, facts_name = module+"Base", module+"Formatting", module+"Facts"
    base = header(module, [])
    for i, value in enumerate(values):
        base += [f"def cell{i} : SRCell.Cell FloatFormat.binary64 :=",
                 f"  ⟨{rational_literal(str(value))},by with_unfolding_all decide⟩"]
        for name, expression, raw in [
                ("lower", f"SRCell.lowerValue FloatFormat.binary64 cell{i}.input", str(decode(int(report['magnitude_lower_bits'][i])))),
                ("upper", f"SRCell.upperValue FloatFormat.binary64 cell{i}.input", str(decode(int(report['magnitude_upper_bits'][i])))),
                ("ideal", f"SRCell.probability FloatFormat.binary64 cell{i}.input", report['ideal_magnitude_upper_probabilities_exact'][i]),
                ("executed", f"cell{i}.roundProbability", report['executed_magnitude_upper_probabilities_exact'][i]),
                ("gap", f"cell{i}.gap", report['endpoint_gaps_exact'][i])]:
            base += [f"theorem cell{i}_{name}_checked : {expression} = {rational_literal(raw)} := by",
                     "  with_unfolding_all decide"]
        base += [f"theorem cell{i}_drift_checked : cell{i}.drift = {rational_literal(report['coordinate_drift_exact'][i])} := by",
                 "  unfold SRCell.Cell.drift",
                 f"  rw [cell{i}_executed_checked,cell{i}_ideal_checked,cell{i}_upper_checked,cell{i}_lower_checked]",
                 "  norm_num1"]
    base += [f"def inputs : Vector ℚ {N} :=",
             "  ⟨#["+", ".join(rational_literal(str(value)) for value in values)+"],rfl⟩",
             f"def plan : Stochastic.SRVector.Plan {N} :=",
             "  ⟨⟨#["+", ".join(f"cell{i}" for i in range(N))+"],rfl⟩,by decide⟩",
             "def prepared : Stochastic.SRVector.Prepared inputs :=",
             "  ⟨plan,by with_unfolding_all decide⟩",
             "theorem preparation_checked : Stochastic.SRVector.prepare inputs (by decide) = .ok prepared := by",
             "  with_unfolding_all rfl",
             f"def weights : Vector ℚ {N} :=",
             "  ⟨#["+", ".join(rational_literal(str(value)) for value in weights)+"],rfl⟩",
             f"def weight (i : Fin {N}) : ℚ := weights[i.val]",
             "def sourceWords : Array UInt64 := #["+", ".join(map(str, words))+"]",
             f"def words (i : Fin {W}) : UInt64 := sourceWords[i.val]'(by change i.val < {W}; exact i.isLt)",
             "def config : CLI.SRVector.Config :=",
             f"  {{path := \"execution-input\",moment := {moment},threshold := {rational_literal(str(threshold))},",
             "    words := some sourceWords.toList,json := true}",
             "def validated : CLI.SRVector.Validated :=",
             "  ⟨config,by with_unfolding_all decide,by with_unfolding_all decide,",
             "    by with_unfolding_all decide,by with_unfolding_all decide⟩",
             f"def recordedCoefficients : Vector (Fin BinaryGenerator.cardinal) {2*W} :=",
             "  ⟨#["+", ".join(f"⟨{c},by decide⟩" for c in coefficients(words))+"],rfl⟩",
             "theorem coefficients_checked : NativeEven.coefficients words = recordedCoefficients := by",
             "  with_unfolding_all decide",
             "def result := plan.execute words"]
    for i, (sample, output, observed) in enumerate(zip(report["sample_words"], report["output_bits"], report["output_exact"])):
        index = f"(⟨{i},by decide⟩ : Fin {N})"
        base += [f"theorem sample{i}_checked : BinaryGenerator.seededIndex words (plan.point {index}) =",
                 f"    (⟨{sample},by decide⟩ : Fin BinaryGenerator.cardinal) := by",
                 "  rw [← NativeEven.counter_eq]", "  unfold NativeEven.counter",
                 "  rw [coefficients_checked]", "  with_unfolding_all decide",
                 f"theorem output{i}_checked : result.values[{i}].toBits = ({output} : UInt64) := by",
                 f"  change ((plan.round words)[{index}.val]).toBits = _",
                 f"  rw [plan.round_get words {index},sample{i}_checked]",
                 "  with_unfolding_all decide",
                 f"theorem observed{i}_checked : Numeric.IEEE.observed result.values[{i}] = {rational_literal(observed)} := by",
                 f"  change Numeric.IEEE.observed ((plan.round words)[{index}.val]) = _",
                 f"  rw [plan.round_observed words {index},sample{i}_checked]",
                 "  with_unfolding_all decide"]
    base += [f"theorem all_outputs_finite (source : EntropyVector.Words {W}) (i : Fin {N}) :",
             "    ((plan.execute source).values[i.val]).isFinite = true := plan.round_finite source i",
             f"theorem operation_count_checked : result.values.size = {N} := rfl"]
    for key, accessor in [("drift", "drift"), ("gap", "gap")]:
        field = "coordinate_drift_exact" if key == "drift" else "endpoint_gaps_exact"
        base += [f"def recorded{key.title()} : Vector ℚ {N} :=",
                 "  ⟨#["+", ".join(rational_literal(item) for item in report[field])+"],rfl⟩",
                 f"theorem {key}_values (i : Fin {N}) : (plan.cell i).{accessor} = recorded{key.title()}[i.val] := by",
                 "  fin_cases i"]
        base += [f"  · exact cell{i}_{key}_checked" for i in range(N)]

    formatting = FormattingFacts()
    facts = header(module, [base_name, format_name])
    serialized: list[str] = []
    list_fields = {
        "seed_words": ("List.ofFn words", "UInt64.toNat", "fun word => toString word.toNat", "Nat"),
        "generator_coefficients": (f"List.ofFn (BinaryGenerator.wordEquiv {W} words)", "fun value => value.val", "fun value => toString value.val", "Nat"),
        "sample_words": ("result.words.toList", "fun word => word.val", "fun word => toString word.val", "Nat"),
        "input_exact": ("List.ofFn plan.cell", "fun cell => cell.input", "fun cell => toString cell.input", "ℚ"),
        "weights_exact": ("weights.toList", "fun value => value", "toString", "ℚ"),
        "output_bits": ("result.values.toList", "fun value => value.toBits.toNat", "fun value => toString value.toBits.toNat", "Nat"),
        "output_exact": ("result.values.toList", "Numeric.IEEE.observed", "fun value => toString (Numeric.IEEE.observed value)", "ℚ"),
        "magnitude_lower_bits": ("List.ofFn plan.cell", "fun cell => (Float.ofModel (Model.toFloatModel (SRCell.lower FloatFormat.binary64 cell.input))).toBits.toNat", "fun cell => toString (Float.ofModel (Model.toFloatModel (SRCell.lower FloatFormat.binary64 cell.input))).toBits.toNat", "Nat"),
        "magnitude_upper_bits": ("List.ofFn plan.cell", "fun cell => (Float.ofModel (Model.toFloatModel (SRCell.upper FloatFormat.binary64 cell.input))).toBits.toNat", "fun cell => toString (Float.ofModel (Model.toFloatModel (SRCell.upper FloatFormat.binary64 cell.input))).toBits.toNat", "Nat"),
        "endpoint_gaps_exact": ("List.ofFn plan.cell", "fun cell => cell.gap", "fun cell => toString cell.gap", "ℚ"),
        "ideal_magnitude_upper_probabilities_exact": ("List.ofFn plan.cell", "fun cell => SRCell.probability FloatFormat.binary64 cell.input", "fun cell => toString (SRCell.probability FloatFormat.binary64 cell.input)", "ℚ"),
        "executed_magnitude_upper_probabilities_exact": ("List.ofFn plan.cell", "fun cell => cell.roundProbability", "fun cell => toString cell.roundProbability", "ℚ"),
        "coordinate_drift_exact": ("List.ofFn plan.cell", "fun cell => cell.drift", "fun cell => toString cell.drift", "ℚ"),
    }
    for key, (collection, projection, text_projection, type_name) in list_fields.items():
        raw = report[key]
        text_names = [formatting.natural(int(item)) if type_name == "Nat" else formatting.rational(item) for item in raw]
        literals = raw if type_name == "Nat" else [rational_literal(item) for item in raw]
        name = "report_"+key
        value_proof = ["  with_unfolding_all decide"]
        if key == "coordinate_drift_exact":
            value_proof = ["  rw [List.map_ofFn]",
                           "  change List.ofFn (fun i => (plan.cell i).drift) = _",
                           "  have h : (fun i => (plan.cell i).drift) = (fun i => recordedDrift[i.val]) := funext drift_values",
                           "  rw [h]", "  with_unfolding_all rfl"]
        facts += [f"theorem {name}_values : ({collection}).map ({projection}) =",
                  "    (["+", ".join(literals)+f"] : List {type_name}) := by", *value_proof,
                  f"theorem {name}_text : ({collection}).map ({text_projection}) =",
                  "    (["+", ".join(map(text_expression, raw))+ "] : List String) := by",
                  "  calc",
                  f"    _ = (({collection}).map ({projection})).map (fun value : {type_name} => toString value) := by",
                  "      rw [List.map_map]", "      rfl", "    _ = _ := by",
                  f"      rw [{name}_values]",
                  "      simp only [List.map_cons,List.map_nil,"+", ".join(dict.fromkeys(text_names))+"]"]
        serialized.append(name+"_text")
    rational_fields = {
        "weighted_error_exact": "plan.weightedError weight words",
        "weighted_error_mean_exact": "plan.drift weight",
        "finite_word_drift_allowance_exact": "plan.driftBound weight",
        "squared_gap_energy_exact": "plan.energy weight",
        "centered_even_moment_upper_bound_exact": f"plan.momentBound weight {W}",
        "requested_threshold_exact": "config.threshold",
        "error_threshold_exact": "config.threshold+plan.driftBound weight",
        "error_probability_upper_bound_exact": f"plan.tailBound weight {W} config.threshold",
    }
    for key, expression in rational_fields.items():
        name, literal = "report_"+key+"_text", rational_literal(report[key])
        text_fact = formatting.rational(report[key])
        value_proof = ["  with_unfolding_all decide"]
        if key == "weighted_error_mean_exact":
            value_proof = ["  unfold Stochastic.SRVector.Plan.drift", "  simp_rw [drift_values]",
                           "  with_unfolding_all decide"]
        elif key == "finite_word_drift_allowance_exact":
            value_proof = ["  unfold Stochastic.SRVector.Plan.driftBound", "  simp_rw [gap_values]",
                           "  with_unfolding_all decide"]
        elif key == "squared_gap_energy_exact":
            value_proof = ["  unfold Stochastic.SRVector.Plan.energy", "  simp_rw [gap_values]",
                           "  with_unfolding_all decide"]
        elif key == "centered_even_moment_upper_bound_exact":
            value_proof = ["  unfold Stochastic.SRVector.Plan.momentBound",
                           "  rw [report_squared_gap_energy_exact_text_value]", "  with_unfolding_all decide"]
        elif key == "error_threshold_exact":
            value_proof = ["  rw [report_finite_word_drift_allowance_exact_text_value,report_requested_threshold_exact_text_value]",
                           "  with_unfolding_all decide"]
        elif key == "error_probability_upper_bound_exact":
            value_proof = ["  unfold Stochastic.SRVector.Plan.tailBound",
                           "  rw [report_centered_even_moment_upper_bound_exact_text_value,report_requested_threshold_exact_text_value]",
                           "  with_unfolding_all decide"]
        facts += [f"theorem {name}_value : {expression} = {literal} := by",
                  *value_proof,
                  f"theorem {name} : toString ({expression}) = {text_expression(report[key])} := by",
                  f"  rw [{name}_value]", f"  exact {text_fact}"]
        serialized.append(name)
    facts += ["theorem threshold_exceeded_checked :",
              "    decide (config.threshold+plan.driftBound weight ≤ |plan.weightedError weight words|) =",
              f"    {str(report['threshold_exceeded']).lower()} := by",
              "  rw [report_error_threshold_exact_text_value,report_weighted_error_exact_text_value]",
              "  with_unfolding_all decide"]

    root = header(module, [base_name, format_name, facts_name])
    root += ["def reported : List (String × Json) := ["+
             ", ".join("("+json.dumps(key)+", "+json_literal(report[key])+")" for key in REPORT_FIELDS)+"]",
             "theorem report_checked : CLI.SRVector.report validated plan weights words = reported := by",
             "  dsimp only [CLI.SRVector.report]",
             "  change ["+
             ", ".join("("+json.dumps(key)+", "+_report_expression(key, N, W, moment)+")" for key in REPORT_FIELDS)+"] = reported",
             "  simp only ["+", ".join([*serialized, "threshold_exceeded_checked"])+"]",
             "  with_unfolding_all rfl",
             "theorem report_json_checked : Json.mkObj (CLI.SRVector.report validated plan weights words) = Json.mkObj reported :=",
             "  congrArg Json.mkObj report_checked",
             "theorem ensemble_probability_checked :",
             f"    (EntropyVector.seedProgram {W}).law.toMeasure.real",
             "      {source | (config.threshold+plan.driftBound weight : ℝ) ≤",
             "        |(plan.weightedError weight source : ℝ)|} ≤",
             f"      ({rational_literal(report['error_probability_upper_bound_exact'])} : ℝ) := by",
             "  have h := CLI.SRVector.reported_probability_bound validated plan weights",
             f"  change _ ≤ (plan.tailBound weight {W} config.threshold : ℝ) at h",
             "  rw [report_error_probability_upper_bound_exact_text_value] at h", "  exact h"]
    return {base_name: source(base, module),
            format_name: source(header(module, [])+formatting.lines, module),
            facts_name: source(facts, module), module: source(root, module)}


def _report_expression(key: str, N: int, W: int, moment: int) -> str:
    """Explicit form of the public report after its local lets are reduced."""
    constants = {
        "schema_version": "toJson (1 : Nat)", "version": "toJson CLI.version",
        "algorithm": 'toJson "native_fixed_vector_binary64_sr_v1"', "target_format": 'toJson "binary64"',
        "rows": f"toJson ({N} : Nat)", "maximal_moment": f"toJson ({moment} : Nat)",
        "independence_order": f"toJson ({2*W} : Nat)", "key_bits": f"toJson ({64*W} : Nat)",
        "seed_source": 'toJson "explicit_word_vector"', "reference_seed_law": 'toJson "uniform_joint_uint64_vector"',
        "ensemble_bound_proved": "Json.bool true", "physical_source_law_proved": "Json.bool false",
        "seed_rejection_probability_exact": 'toJson "0"', "rounding_failure_probability_exact": 'toJson "0"',
        "rounding_implementation": 'toJson "FloatLib_endpoints_add_and_truncate_word_threshold"',
        "error_observation": 'toJson "exact_linear_form_of_stored_native_float_vector"',
        "threshold_exceeded": "toJson (decide (config.threshold+plan.driftBound weight ≤ |plan.weightedError weight words|))",
    }
    if key in constants:
        return constants[key]
    lists = {
        "seed_words": "(List.ofFn words).map (fun word => toString word.toNat)",
        "generator_coefficients": f"(List.ofFn (BinaryGenerator.wordEquiv {W} words)).map (fun value => toString value.val)",
        "sample_words": "result.words.toList.map (fun word => toString word.val)",
        "input_exact": "(List.ofFn plan.cell).map (fun cell => toString cell.input)",
        "weights_exact": "weights.toList.map toString",
        "output_bits": "result.values.toList.map (fun value => toString value.toBits.toNat)",
        "output_exact": "result.values.toList.map (fun value => toString (Numeric.IEEE.observed value))",
        "magnitude_lower_bits": "(List.ofFn plan.cell).map (fun cell => toString (Float.ofModel (Model.toFloatModel (SRCell.lower FloatFormat.binary64 cell.input))).toBits.toNat)",
        "magnitude_upper_bits": "(List.ofFn plan.cell).map (fun cell => toString (Float.ofModel (Model.toFloatModel (SRCell.upper FloatFormat.binary64 cell.input))).toBits.toNat)",
        "endpoint_gaps_exact": "(List.ofFn plan.cell).map (fun cell => toString cell.gap)",
        "ideal_magnitude_upper_probabilities_exact": "(List.ofFn plan.cell).map (fun cell => toString (SRCell.probability FloatFormat.binary64 cell.input))",
        "executed_magnitude_upper_probabilities_exact": "(List.ofFn plan.cell).map (fun cell => toString cell.roundProbability)",
        "coordinate_drift_exact": "(List.ofFn plan.cell).map (fun cell => toString cell.drift)",
    }
    if key in lists:
        return "toJson ("+lists[key]+")"
    rationals = {
        "weighted_error_exact": "plan.weightedError weight words", "weighted_error_mean_exact": "plan.drift weight",
        "finite_word_drift_allowance_exact": "plan.driftBound weight", "squared_gap_energy_exact": "plan.energy weight",
        "centered_even_moment_upper_bound_exact": f"plan.momentBound weight {W}", "requested_threshold_exact": "config.threshold",
        "error_threshold_exact": "config.threshold+plan.driftBound weight",
        "error_probability_upper_bound_exact": f"plan.tailBound weight {W} config.threshold",
    }
    require(key in rationals, "unrecognized public fixed-vector report field")
    return "toJson (toString ("+rationals[key]+"))"


def negative_witnesses(report: dict, module: str) -> dict[str, str]:
    prefix = "\n".join(header(module+"Bad", [module]))+"\nopen "+module+"\n"
    suffix = "\nend "+module+"Bad\n"
    forged = list(report["seed_words"])
    forged[-1] = str(int(forged[-1]) ^ 1)
    return {
        "altered_output": prefix+
            f"theorem changed_output : result.values[0].toBits = ({int(report['output_bits'][0])^1} : UInt64) := by\n"
            "  rw [output0_checked]\n  with_unfolding_all decide"+suffix,
        "altered_source_words": prefix+
            "def forgedWords : Array UInt64 := #["+", ".join(forged)+"]\n"
            "theorem changed_source : forgedWords = sourceWords := by\n  with_unfolding_all decide"+suffix,
        "altered_generator_state": prefix+
            "theorem changed_sample : BinaryGenerator.seededIndex words (plan.point ⟨0,by decide⟩) =\n"
            f"    (⟨{int(report['sample_words'][0])^1},by decide⟩ : Fin BinaryGenerator.cardinal) := by\n"
            "  rw [sample0_checked]\n  with_unfolding_all decide"+suffix,
        "altered_operation_count": prefix+
            f"theorem changed_count : result.values.size = {report['rows']+1} := by\n"
            "  rw [operation_count_checked]\n  with_unfolding_all decide"+suffix,
        "altered_statistical_bound": prefix+
            f"theorem changed_bound : plan.tailBound weight {report['maximal_moment']//2} config.threshold = "
            +rational_literal(str(Fraction(report['error_probability_upper_bound_exact'])+1))+" := by\n"
            "  rw [report_error_probability_upper_bound_exact_text_value]\n  with_unfolding_all decide"+suffix,
    }


def certify_vector(input_path: Path, moment: int, threshold: Fraction, words: list[int], label: str) -> dict:
    captured = capture_native_inputs(label, input_path=input_path)
    input_hash = sha256(input_path)
    executable = ROOT/".lake/build/bin/provenchance"
    executable_hash = sha256(executable)
    values, weights = [], []
    for line in input_path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        fields = line.split(",")
        require(len(fields) in (1, 2), "invalid fixed-vector witness input row")
        values.append(Fraction(fields[0]))
        weights.append(Fraction(fields[1]) if len(fields) == 2 else Fraction(1))
    args = [str(executable), "sr-vector", str(input_path), "--moment", str(moment),
            "--threshold", str(threshold), "--seed-words", ",".join(map(str, words)), "--json"]
    result = process(args, quiet=True)
    require(result.returncode == 0 and not result.stderr, "fixed-vector native execution failed: "+result.stderr)
    report = json.loads(result.stdout)
    check_output(report, values, weights, words, moment, threshold)
    WORK.mkdir(parents=True, exist_ok=True)
    trace = WORK/(label+".trace.json")
    trace.write_text(result.stdout)
    trace_hash = sha256(trace)
    module = "SRVectorExecutionProof"
    certified = certify_sources(witness(report, values, weights, words, moment, threshold, module),
                                module, label, negative_witnesses(report, module))
    require(input_hash == sha256(input_path) and executable_hash == sha256(executable)
            and trace_hash == sha256(trace), "fixed-vector input, executable or report changed during certification")
    check_native_inputs(captured, trace, trace_hash, input_path=input_path)
    record = {"protocol": "native_fixed_vector_sr_execution_v1", "algorithm": report["algorithm"],
              "label": label, "input": captured["input_path"], "input_sha256": input_hash,
              "independent_input_interpretation": True, "independent_ieee_operation_replay": True,
              "complete_standard_json_report_checked": True, "ensemble_probability_checked": True,
              "trace_sha256": trace_hash, "native_executable_sha256": executable_hash,
              "standard_json_fields_checked": len(REPORT_FIELDS), "preparation_checked": True,
              "rows": len(values), "maximal_moment": moment,
              "seed_words": report["seed_words"], "input_rationals": list(map(str, values)),
              "weights_rationals": list(map(str, weights)), **certified, **captured}
    return write_native_record(record)


def release_witnesses() -> list[dict]:
    return [certify_vector(ROOT/"examples/sr-vector.txt", 4, Fraction(1, 10**13),
                           [MASK, 17], "sr-vector-fixed"),
            certify_vector(ROOT/"examples/sr-vector-subnormal.txt", 6, Fraction(1, 2**1080),
                           [MASK, MASK-1, MASK-2], "sr-vector-subnormal"),
            certify_vector(ROOT/"examples/sr-vector.txt", 32, Fraction(1, 10**13),
                           [MASK-i for i in range(16)], "sr-vector-order32")]
