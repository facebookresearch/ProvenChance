#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent certificates for the actual Freivalds/Clopper–Pearson report.

Trial outputs, the modular validation truth, all exact bisections, the full
standard JSON report and the false-certification theorem are checked in Lean.
The Python binomial expansion is a proposal, never a trusted certificate.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import json

from certify import WORK
from cp_tests import replay, tail
from even_witness import json_literal
from execution import capture_native_inputs, check_native_inputs, certify_sources, write_native_record
from finite_witness import rational_literal
from formatting_witness import FormattingFacts
from sr_vector_witness import header as standard_header, source
from reference import PRIME, seed_for_word
from schema import validate
from verification import ROOT, process, require, sha256


REPORT_FIELDS = (
    "schema_version", "version", "algorithm", "dimension", "modulus", "validation_product_equal",
    "validation_matrix_products", "matrix_vector_products_per_trial", "trials", "failures",
    "unavailable_trials", "bisections", "requested_error_level_exact", "maximum_failure_probability_exact",
    "endpoint_lower_exact", "endpoint_upper_exact", "endpoint_width_exact", "outcome", "failure_definition",
    "seed_words", "seed_source", "reference_seed_law", "ensemble_bound_proved", "physical_source_law_proved",
)


def header(module: str, imports: list[str]) -> list[str]:
    return standard_header(module, ["Stochastic.Verification.StatisticalContracts", *imports])


def witness(report: dict, matrices: list[list[int]], words: list[int], level: Fraction,
            epsilon: Fraction, fuel: int, module: str) -> dict[str, str]:
    n, trials = report["dimension"], report["trials"]
    s, unavailable, truth = report["failures"], report["unavailable_trials"], report["validation_product_equal"]
    require(0 < n <= 4 and 0 < trials <= 128 and len(words) == n*trials and 0 < fuel <= 48,
            "CP execution exceeds the checking profile")
    require(set(report) == set(REPORT_FIELDS), "CP report has missing or unexpected fields")
    base_name, format_name = module+"Base", module+"Formatting"
    base = header(module, [])
    for name, values in zip(["A", "B", "C"], matrices):
        require(len(values) == n*n, "incorrect witness matrix shape")
        base += [f"def entries{name} : Array (ZMod Seed64.prime) := #["+", ".join(map(str, values))+"]",
                 f"def matrix{name} (i j : Fin {n}) : ZMod Seed64.prime :=",
                 f"  entries{name}[i.val*{n}+j.val]'(by change i.val*{n}+j.val < {n*n}; have hi := i.isLt; have hj := j.isLt; omega)"]
    base += [f"def matrices : CLI.Certify.Matrices {n} := ⟨matrixA,matrixB,matrixC⟩",
             "def truth : Bool := "+str(truth).lower(),
             "theorem truth_checked : decide (matrices.A*matrices.B = matrices.C) = truth := by",
             "  with_unfolding_all decide",
             "def sourceWords : Array UInt64 := #["+", ".join(map(str, words))+"]"]
    if all(word == words[0] for word in words):
        base += [f"def words : EntropyVector.Words {n*trials} := fun _ => {words[0]}"]
    else:
        base += [f"def words (i : Fin {n*trials}) : UInt64 :=",
                 f"  sourceWords[i.val]'(by change i.val < {n*trials}; exact i.isLt)"]
    outputs = []
    for i in range(trials):
        local = words[n*i:n*(i+1)]
        failures_i, missing, local_truth = replay(*[[row[j*n:(j+1)*n] for j in range(n)] for row in matrices], local)
        output = "none" if missing else "some "+str(local_truth != bool(failures_i)).lower()
        outputs.append(output)
    constant = all(word == words[0] for word in words)
    recorded = f"  Vector.replicate {trials} ({outputs[0]})" if constant else "  ⟨#["+", ".join(outputs)+"],rfl⟩"
    base += [f"def recordedResults : Vector (Option Bool) {trials} :=", recorded,
             f"theorem results_checked : CLI.Certify.results {trials} matrices words = recordedResults := by",
             "  apply Vector.ext", "  intro i hi",
             f"  let trial : Fin {trials} := ⟨i,hi⟩"]
    if constant:
        require(len(set(outputs)) == 1, "a constant tape produced inconsistent reference trial outputs")
        base += [f"  have h (j : Fin {trials}) : (CLI.Certify.results {trials} matrices words)[j.val] = {outputs[0]} := by",
                 "    rw [CLI.Certify.results,Vector.getElem_ofFn]",
                 f"    change Freivalds.seededCheck matrices.A matrices.B matrices.C (fun _ : Fin {n} => ({words[0]} : UInt64)) = {outputs[0]}",
                 "    with_unfolding_all decide", "  rw [h trial]",
                 "  simp only [recordedResults,Vector.getElem_replicate]"]
    else:
        del base[-3:]
        base += [f"  have h (i : Fin {trials}) : (CLI.Certify.results {trials} matrices words)[i.val] = recordedResults[i.val] := by",
                 "    fin_cases i"]
        base += ["    · with_unfolding_all decide"]*trials
        base += ["  exact Vector.ext (fun i hi => h ⟨i,hi⟩)"]
    base += [f"theorem failures_checked : SeededTrials.count (fun i : Fin {trials} =>",
             f"    CLI.Certify.failed truth (CLI.Certify.results {trials} matrices words)[i.val]) =",
             f"    (⟨{s},by decide⟩ : Fin ({trials}+1)) := by",
             "  rw [results_checked]", "  with_unfolding_all decide",
             f"theorem unavailable_checked : (CLI.Certify.results {trials} matrices words).toList.count none = {unavailable} := by",
             "  rw [results_checked]", "  with_unfolding_all decide",
             "abbrev config : CLI.Certify.Config :=",
             f"  {{path := \"execution-input\",dimension := {n},trials := {trials},level := {rational_literal(str(level))},",
             f"    epsilon := {rational_literal(str(epsilon))},fuel := {fuel},words := some sourceWords.toList,json := true}}",
             "theorem zero_count_recurrence (N : Nat) (p : ℚ) : BinomialCDF.recurrence N 0 p = (1-p)^N := by",
             "  induction N with", "  | zero => simp only [BinomialCDF.recurrence,pow_zero]",
             "  | succ N ih => simp only [BinomialCDF.recurrence,ih,pow_succ]; ring"]
    points = [(Fraction(), Fraction(1))]
    for _ in range(fuel if s < trials else 0):
        lower, upper = points[-1]
        mid = (lower+upper)/2
        points.append((lower, mid) if tail(trials, s, mid) < level else (mid, upper))
    if s == trials:
        points = [(Fraction(1), Fraction(1))]
    for i, (lower, upper) in enumerate(points):
        base += [f"def points{i} : ClopperPearson.Endpoints :=",
                 f"  ⟨{rational_literal(str(lower))},{rational_literal(str(upper))}⟩"]
    sources = {base_name: source(base, module)}
    block_names = []
    for start in range(0, len(points)-1, 8):
        block_name = module+"Bisection"+str(len(block_names))
        block_names.append(block_name)
        block = header(module, [base_name])
        for i in range(start, min(start+8, len(points)-1)):
            mid = sum(points[i], Fraction())/2
            cdf = tail(trials, s, mid)
            block += [f"theorem cdf{i}_checked : BinomialCDF.integerEvaluate {trials} {s} {rational_literal(str(mid))} =",
                      f"    {rational_literal(str(cdf))} := by", "  rw [BinomialCDF.integerEvaluate_correct]"]
            if s == 0:
                block += ["  rw [zero_count_recurrence]", "  norm_num1"]
            else:
                block += ["  with_unfolding_all decide"]
            block += [f"theorem step{i}_checked : ClopperPearson.step {trials} {s} config.level points{i} = points{i+1} := by",
                      "  unfold ClopperPearson.step",
                      f"  have hmid : (points{i}.lower+points{i}.upper)/2 = {rational_literal(str(mid))} := by with_unfolding_all decide",
                      "  rw [hmid]", "  dsimp only", f"  rw [cdf{i}_checked]", "  with_unfolding_all decide"]
        sources[block_name] = source(block, module)
    assembly_name = module+"Endpoints"
    assembly = header(module, [base_name, *block_names])
    if s < trials:
        assembly += [f"theorem bisect{fuel}_checked : ClopperPearson.bisect {trials} {s} config.level 0 points{fuel} = points{fuel} := rfl"]
        for i in reversed(range(fuel)):
            assembly += [f"theorem bisect{i}_checked : ClopperPearson.bisect {trials} {s} config.level {fuel-i} points{i} = points{fuel} := by",
                         f"  rw [ClopperPearson.bisect,step{i}_checked,bisect{i+1}_checked]"]
        assembly += [f"theorem interval_checked : ClopperPearson.interval {trials} {s} config.level {fuel} = points{fuel} := by",
                     "  unfold ClopperPearson.interval", "  rw [ite_eq_left (by decide)]", "  exact bisect0_checked"]
        final = fuel
    else:
        assembly += [f"theorem interval_checked : ClopperPearson.interval {trials} {s} config.level {fuel} = points0 := by",
                     "  with_unfolding_all decide"]
        final = 0
    sources[assembly_name] = source(assembly, module)
    formatting = FormattingFacts()
    fields = {
        "requested_error_level_exact": "config.level", "maximum_failure_probability_exact": "config.epsilon",
        "endpoint_lower_exact": f"points{final}.lower", "endpoint_upper_exact": f"points{final}.upper",
        "endpoint_width_exact": f"points{final}.upper-points{final}.lower",
    }
    text_names = [formatting.rational_expression("report_"+key+"_text", expression, report[key])
                  for key, expression in fields.items()]
    seed_facts = [formatting.natural(word) for word in words]
    formatting.lines += ["theorem seed_values_checked : (List.ofFn words).map UInt64.toNat =",
                         "    (["+", ".join(map(str, words))+"] : List Nat) := by with_unfolding_all decide",
                         "theorem seed_text_checked : (List.ofFn words).map (fun word => toString word.toNat) =",
                         "    (["+", ".join(map(json.dumps, report['seed_words']))+"] : List String) := by",
                         "  calc", "    _ = ((List.ofFn words).map UInt64.toNat).map (fun value : Nat => toString value) := by",
                         "      rw [List.map_map]", "      rfl", "    _ = _ := by",
                         "      rw [seed_values_checked]",
                         "      simp only [List.map_cons,List.map_nil,"+", ".join(dict.fromkeys(seed_facts))+"]"]
    sources[format_name] = source(header(module, [base_name, assembly_name])+formatting.lines, module)
    count = f"SeededTrials.count (fun i : Fin {trials} => CLI.Certify.failed truth (CLI.Certify.results {trials} matrices words)[i.val])"
    actual_points = f"ClopperPearson.interval {trials} ({count}).val config.level {fuel}"
    expressions = {
        "schema_version": "toJson (1 : Nat)", "version": "toJson CLI.version",
        "algorithm": 'toJson "certify_freivalds_v1"', "dimension": f"toJson ({n} : Nat)",
        "modulus": "toJson Seed64.prime", "validation_product_equal": "toJson truth",
        "validation_matrix_products": "toJson (1 : Nat)", "matrix_vector_products_per_trial": "toJson (3 : Nat)",
        "trials": f"toJson ({trials} : Nat)", "failures": f"toJson ({count}).val",
        "unavailable_trials": f"toJson ((CLI.Certify.results {trials} matrices words).toList.count none)",
        "bisections": f"toJson ({fuel} : Nat)", "requested_error_level_exact": "toJson (toString config.level)",
        "maximum_failure_probability_exact": "toJson (toString config.epsilon)",
        "endpoint_lower_exact": f"toJson (toString ({actual_points}).lower)",
        "endpoint_upper_exact": f"toJson (toString ({actual_points}).upper)",
        "endpoint_width_exact": f"toJson (toString (({actual_points}).upper-({actual_points}).lower))",
        "outcome": f'toJson (if ({actual_points}).upper ≤ config.epsilon then "certified" else "inconclusive")',
        "failure_definition": 'toJson "wrong_modular_answer_or_unavailable"',
        "seed_words": "toJson ((List.ofFn words).map (fun word => toString word.toNat))",
        "seed_source": 'toJson "explicit_word_vector"', "reference_seed_law": 'toJson "uniform_joint_uint64_vector"',
        "ensemble_bound_proved": "Json.bool true", "physical_source_law_proved": "Json.bool false",
    }
    root = header(module, [base_name, assembly_name, format_name])
    root += [f"theorem points_checked : {actual_points} = points{final} := by",
             "  rw [failures_checked]", "  exact interval_checked",
             "def reported : List (String × Json) := ["+
             ", ".join("("+json.dumps(key)+", "+json_literal(report[key])+")" for key in REPORT_FIELDS)+"]",
             "theorem report_checked : CLI.Certify.report config matrices truth words = reported := by",
             "  change ["+", ".join("("+json.dumps(key)+", "+expressions[key]+")" for key in REPORT_FIELDS)+"] = reported",
             "  rw [points_checked,failures_checked,unavailable_checked]",
             "  rw ["+", ".join([*text_names, "seed_text_checked"])+"]",
             "  with_unfolding_all rfl",
             "theorem report_json_checked : Json.mkObj (CLI.Certify.report config matrices truth words) = Json.mkObj reported :=",
             "  congrArg Json.mkObj report_checked",
             "theorem ensemble_probability_checked : CLI.Certify.ReportGuarantee config matrices truth :=",
             "  CLI.Certify.report_guarantee config matrices truth (by with_unfolding_all decide) (by with_unfolding_all decide)"]
    sources[module] = source(root, module)
    return sources


def negative_witnesses(report: dict, module: str) -> dict[str, str]:
    prefix = "\n".join(header(module+"Bad", [module]))+"\nopen "+module+"\n"
    suffix = "\nend "+module+"Bad\n"
    forged = list(report["seed_words"])
    forged[-1] = str(int(forged[-1]) ^ 1)
    return {
        "altered_output": prefix+
            "theorem changed_endpoint : (ClopperPearson.interval config.trials "+str(report['failures'])+" config.level config.fuel).upper = "+
            rational_literal(str(Fraction(report['endpoint_upper_exact'])+1))+" := by\n"
            "  rw [interval_checked]\n  with_unfolding_all decide"+suffix,
        "altered_source_words": prefix+"def forgedWords : Array UInt64 := #["+", ".join(forged)+"]\n"
            "theorem changed_source : forgedWords = sourceWords := by\n  with_unfolding_all decide"+suffix,
        "altered_operation_count": prefix+
            "theorem changed_count : (SeededTrials.count (fun i : Fin config.trials => CLI.Certify.failed truth\n"
            "    (CLI.Certify.results config.trials matrices words)[i.val])).val = "+str(report['failures']+1)+" := by\n"
            "  rw [failures_checked]\n  decide"+suffix,
        "altered_statistical_bound": prefix+
            "theorem changed_level : config.level = "+rational_literal(str(Fraction(report['requested_error_level_exact'])+1))+" := by\n"
            "  with_unfolding_all decide"+suffix,
    }


def certify_cp(input_path: Path, n: int, trials: int, level: Fraction, epsilon: Fraction,
               fuel: int, words: list[int], label: str) -> dict:
    captured = capture_native_inputs(label, input_path=input_path)
    input_hash, executable = sha256(input_path), ROOT/".lake/build/bin/provenchance"
    executable_hash = sha256(executable)
    entries = [int(line.strip()) for line in input_path.read_text().splitlines()
               if line.strip() and not line.lstrip().startswith("#")]
    require(len(entries) == 3*n*n and len(words) == trials*n, "invalid CP witness input")
    matrices = [entries[i*n*n:(i+1)*n*n] for i in range(3)]
    matrix_rows = [[values[i*n:(i+1)*n] for i in range(n)] for values in matrices]
    failures, unavailable, truth = replay(*matrix_rows, words)
    result = process([str(executable), "certify", "matrix-check", str(input_path), "--dimension", str(n),
                      "--trials", str(trials), "--delta", str(float(level)), "--epsilon", str(float(epsilon)),
                      "--bits", str(fuel), "--seed-words", ",".join(map(str, words)), "--json"], quiet=True)
    require(result.returncode == 0 and not result.stderr, "native CP report failed: "+result.stderr)
    report = json.loads(result.stdout)
    validate(report, "certify-output.schema.json")
    require(Fraction(report['requested_error_level_exact']) == level
            and Fraction(report['maximum_failure_probability_exact']) == epsilon,
            "CP decimal option interpretation differs from the exact requested configuration")
    require((report['failures'],report['unavailable_trials'],report['validation_product_equal']) ==
            (failures,unavailable,truth) and report['seed_words'] == list(map(str, words)), "CP trial replay differs")
    from cp_tests import interval
    lower, upper = interval(trials, failures, level, fuel)
    require((Fraction(report['endpoint_lower_exact']),Fraction(report['endpoint_upper_exact'])) == (lower,upper)
            and Fraction(report['endpoint_width_exact']) == upper-lower
            and report['outcome'] == ('certified' if upper <= epsilon else 'inconclusive'), "CP bisection replay differs")
    WORK.mkdir(parents=True, exist_ok=True)
    trace = WORK/(label+".trace.json")
    trace.write_text(result.stdout)
    trace_hash = sha256(trace)
    module = "CPExecutionProof"
    checked = certify_sources(witness(report, matrices, words, level, epsilon, fuel, module), module, label,
                              negative_witnesses(report, module))
    require(input_hash == sha256(input_path) and trace_hash == sha256(trace) and executable_hash == sha256(executable),
            "CP input, executable or report changed during certification")
    check_native_inputs(captured, trace, trace_hash, input_path=input_path)
    record = {"protocol": "native_cp_execution_v1", "label": label, "algorithm": report['algorithm'],
              "input": captured["input_path"], "input_sha256": input_hash,
              "trace_sha256": trace_hash, "native_executable_sha256": executable_hash,
              "dimension": n, "trials": trials, "failures": failures, "unavailable_trials": unavailable,
              "bisections": fuel, "outcome": report['outcome'], "seed_words": report['seed_words'],
              "independent_input_interpretation": True, "independent_integer_operation_replay": True,
              "complete_standard_json_report_checked": True, "standard_json_fields_checked": len(REPORT_FIELDS),
              "ensemble_probability_checked": True, **checked, **captured}
    return write_native_record(record)


def release_witnesses() -> list[dict]:
    return [certify_cp(ROOT/"examples/matrix-product-4.txt",4,128,Fraction(1,20),Fraction(1,10),48,
                       [0]*512,"cp-default"),
            certify_cp(ROOT/"examples/matrix-product-wrong-scalar.txt",1,16,Fraction(1,20),Fraction(1,2),16,
                       [0]*15+[seed_for_word(0)],"cp-wrong-answer"),
            certify_cp(ROOT/"examples/matrix-product-scalar.txt",1,8,Fraction(1,20),Fraction(1,10),8,
                       [seed_for_word(PRIME)]*8,"cp-unavailable")]
