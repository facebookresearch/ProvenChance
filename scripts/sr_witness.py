#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Certify native FloatLib SR results and their complete one-word source."""

from __future__ import annotations

from copy import deepcopy
from fractions import Fraction
import json

from certify import WORK
from execution import capture_native_inputs, check_native_inputs, certify_source
from reference import MASK
from sr_tests import BASE, check_output
from verification import ROOT, process, require, sha256


def witness(report: dict, namespace: str) -> str:
    blocks = report["blocks"]
    words = list(map(int, report["seed_words"]))
    coefficients = list(map(int, report["generator_coefficients"]))
    value = Fraction(report["result_exact"])
    offset = value-BASE
    require(1 <= blocks <= 128 and len(words) == 1 and 0 <= words[0] <= MASK,
            "SR execution exceeds its concrete witness checking profile")
    require(len(coefficients) == 2 and all(0 <= word < 1 << 32 for word in coefficients)
            and offset.denominator == 1 and 0 <= offset <= 2*blocks and offset.numerator % 2 == 0,
            "invalid SR coefficient or result representation")
    offset = offset.numerator
    result_bits = int(report["result_bits"])
    require(0 <= result_bits <= MASK, "invalid native binary64 result encoding")
    lines = ["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.", "module",
             "public import Stochastic.Research.SRFixedVariance",
             "@[expose] public section", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 16000000", "set_option exponentiation.threshold 2048",
             f"namespace {namespace}", "open Stochastic",
             "open Stochastic.Numeric.SRIEEE", "open FloatLib.Floats.Formats.BinaryInterchange",
             f"def blocks : Nat := {blocks}", f"theorem horizon : blocks ≤ 2^30 := by decide",
             f"def sourceWords : Array UInt64 := #[{words[0]}]",
             "def words (i : Fin 1) : UInt64 := sourceWords[i.val]'(by change i.val < 1; exact i.isLt)",
             "theorem coefficients_checked :",
             "    List.ofFn (fun i : Fin 2 => (BinaryGenerator.wordEquiv 1 words i).val) =",
             f"      [{coefficients[0]},{coefficients[1]}] := by with_unfolding_all decide",
             f"theorem additions_checked : 4*blocks = {report['additions']} := by decide",
             f"def observedOffset : Nat := {offset}",
             "theorem offset_bound : observedOffset < base := by decide",
             f"theorem wins_checked : SRFixedInput.wins horizon words = {offset//2} := by",
             "  with_unfolding_all decide",
             "theorem parity_checked : ∀ i : Fin blocks,",
             "    SRFixedInput.entropy horizon words i 2%2 =",
             "      (SRFixedInput.entropy horizon words i 0%2+SRFixedInput.entropy horizon words i 1%2)%2 := by",
             "  with_unfolding_all decide",
             "theorem range_checked : 2*(0+blocks)+4 < base := by decide",
             "theorem model_result : SRFixedInput.evaluate horizon words = some (small observedOffset) := by",
             "  have hoff : 2*SRFixedInput.winsFrom (SRFixedInput.entropy horizon words) blocks 0 (by omega) = observedOffset :=",
             "    (congrArg (fun n : Nat => 2*n) ((SRFixedInput.wins_eq horizon words).symm.trans wins_checked)).trans",
             "      (by with_unfolding_all decide)",
             "  have hrun : SRFixedInput.evaluate horizon words =",
             "      some (small (2*SRFixedInput.winsFrom (SRFixedInput.entropy horizon words) blocks 0 (by omega))) := by",
             "    unfold SRFixedInput.evaluate",
             "    simpa only [Nat.mul_zero,Nat.zero_add] using",
             "      SRFixedInput.runFrom_eq _ parity_checked blocks 0 (by omega) 0 range_checked",
             "  exact hrun.trans",
             "    (congrArg (fun n : Nat => some (small n)) hoff)",
             "theorem native_bits_checked :",
             "    (SRFixedInput.evaluate horizon words).map (fun model =>",
             "      (Float.ofModel (Model.toFloatModel model)).toBits) =",
             f"      some (UInt64.ofNat {result_bits}) := by",
             "  calc",
             "    _ = some ((Float.ofModel (Model.toFloatModel (small observedOffset))).toBits) :=",
             "      congrArg (fun output => output.map (fun model =>",
             "        (Float.ofModel (Model.toFloatModel model)).toBits)) model_result",
             "    _ = _ := congrArg some ((small_native_bits observedOffset offset_bound).trans",
             "      (by with_unfolding_all decide))",
             "theorem rational_result_checked : (SRFixedInput.evaluate horizon words).bind Model.toRat? =",
             f"    some ({value} : ℚ) := by",
             "  calc",
             "    _ = Model.toRat? (small observedOffset) :=",
             "      congrArg (fun output => output.bind Model.toRat?) model_result",
             "    _ = _ := (small_rat observedOffset offset_bound).trans (by with_unfolding_all decide)",
             "theorem error_checked :",
             "    ((SRFixedInput.evaluate horizon words).bind Model.toRat?).map",
             f"      (fun value => value-({BASE}+blocks : ℚ)) = some ({report['error_exact']} : ℚ) := by",
             "  calc",
             f"    _ = (some ({value} : ℚ)).map (fun value => value-({BASE}+blocks : ℚ)) :=",
             f"      congrArg (fun output => output.map (fun value => value-({BASE}+blocks : ℚ))) rational_result_checked",
             "    _ = _ := by with_unfolding_all decide",
             "theorem ensemble_mean_checked :",
             "    (EntropyVector.seedProgram 1).expect (SRFixedInput.roundingError horizon) =",
             f"      ({report['ensemble_error_mean_exact']} : ℝ) := by",
             "  calc",
             "    _ = -(blocks : ℝ)/2 := SRFixedInput.error_mean horizon",
             "    _ = _ := by norm_num [blocks]",
             "theorem ensemble_variance_checked :",
             "    (EntropyVector.seedProgram 1).expect",
             "      (fun source => (SRFixedInput.roundingError horizon source+(blocks : ℝ)/2)^2) =",
             f"      ({report['ensemble_centered_variance_exact']} : ℝ) := by",
             "  calc",
             "    _ = 3*(blocks : ℝ)/4 := SRFixedInput.centered_second_moment horizon",
             "    _ = _ := by norm_num [blocks]",
             "theorem ensemble_mse_checked :",
             "    (EntropyVector.seedProgram 1).expect (fun source => SRFixedInput.roundingError horizon source^2) =",
             f"      ({report['ensemble_mean_squared_error_exact']} : ℝ) := by",
             "  calc",
             "    _ = ((blocks : ℝ)^2+3*(blocks : ℝ))/4 := SRFixedInput.error_second_moment_exact horizon",
             "    _ = _ := by norm_num [blocks]",
             "theorem linear_probability_checked :",
             f"    ({report['linear_loss_probability_sharp_lower_bound_exact']} : ℝ) ≤",
             "      (EntropyVector.seedProgram 1).law.toMeasure.real",
             "        {source | SRFixedInput.roundingError horizon source ≤ -(blocks : ℝ)/4} := by",
             "  calc",
             "    _ = max ((1 : ℝ)/3) ((blocks : ℝ)/((blocks : ℝ)+12)) := by norm_num [blocks]",
             "    _ ≤ _ := SRFixedInput.linear_error_probability_sharp horizon (by decide)",
             f"end {namespace}"]
    return "\n".join(lines)+"\n"


def certify_sr(blocks: int, seed: int, label: str) -> dict:
    captured = capture_native_inputs(label)
    result = process([str(ROOT / ".lake/build/bin/provenchance"), "sr-counterexample", "--blocks", str(blocks),
                      "--seed-words", str(seed), "--json"], quiet=True)
    require(result.returncode == 0, f"native SR witness execution failed: {result.stderr}")
    report = json.loads(result.stdout)
    check_output(report, blocks, seed)
    WORK.mkdir(parents=True, exist_ok=True)
    trace_path = WORK / f"{label}.trace.json"
    trace_path.write_text(result.stdout)
    trace_hash = sha256(trace_path)
    altered_output = deepcopy(report)
    altered_output["result_bits"] = str(int(altered_output["result_bits"]) ^ 1)
    altered_source = deepcopy(report)
    altered_source["seed_words"][0] = str(seed ^ 1)
    altered_count = deepcopy(report)
    altered_count["additions"] += 1
    altered_variance = deepcopy(report)
    altered_variance["ensemble_centered_variance_exact"] = str(Fraction(report["ensemble_centered_variance_exact"])+1)
    altered_bound = deepcopy(report)
    altered_bound["linear_loss_probability_sharp_lower_bound_exact"] = str(Fraction(report["linear_loss_probability_sharp_lower_bound_exact"])+1)
    namespace = "SRExecution_"+label.replace("-", "_")
    negatives = {"altered_output": witness(altered_output, namespace+"Bad"),
                 "altered_source_words": witness(altered_source, namespace+"Bad"),
                 "altered_operation_count": witness(altered_count, namespace+"Bad"),
                 "altered_variance": witness(altered_variance, namespace+"Bad"),
                 "altered_statistical_bound": witness(altered_bound, namespace+"Bad")}
    certificate = certify_source(witness(report, namespace), namespace, label, negatives)
    check_native_inputs(captured, trace_path, trace_hash)
    return {"label": label, "protocol": "scaled_affine_binary64_sr_v1",
            "algorithm": report["algorithm"], "blocks": blocks, "source_words": report["seed_words"],
            "generator_coefficients": report["generator_coefficients"], "result_bits": report["result_bits"],
            "result_exact": report["result_exact"], "error_exact": report["error_exact"],
            "native_trace_sha256": trace_hash, "independent_input_interpretation": True,
            **certificate, **captured}


def release_witnesses() -> list[dict]:
    cases = [(1, 0, "sr-single-block"), (3, 1, "sr-recursive-blocks"), (128, MASK, "sr-default-blocks")]
    return [certify_sr(*case) for case in cases]


if __name__ == "__main__":
    print(release_witnesses())
