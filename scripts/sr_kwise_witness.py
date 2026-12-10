#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independently certify executed k-wise SR models and complete source codecs."""

from __future__ import annotations

from copy import deepcopy
from fractions import Fraction
import json

from certify import WORK
from execution import capture_native_inputs, check_native_inputs, certify_source
from reference import MASK
from sr_kwise_tests import BASE, check_output, fixture_words, source_count
from verification import ROOT, process, require, sha256


def statistical_witness_lines(report: dict) -> list[str]:
    order = report["independence_order"]
    probability = ["      (EntropyVector.seedProgram sourceCount).law.toMeasure.real",
                   "        {source | (blocks : ℝ)/4 ≤ (Numeric.SRBlock.biasSign order : ℝ)*",
                   "          SRGeneralInput.roundingError source_bound source}"]
    mean = Fraction(report["ensemble_error_mean_exact"])
    variance = Fraction(report["ensemble_centered_variance_exact"])
    mse = Fraction(report["ensemble_mean_squared_error_exact"])
    cantelli = Fraction(report["linear_loss_probability_cantelli_lower_bound_exact"])
    sharp = Fraction(report["linear_loss_probability_sharp_lower_bound_exact"])
    center = "SRGeneralInput.roundingError source_bound source-(Numeric.SRBlock.biasSign order : ℝ)*(blocks : ℝ)/2"
    lines = ["theorem ensemble_mean_checked :",
             f"    (EntropyVector.seedProgram sourceCount).expect (SRGeneralInput.roundingError source_bound) = ({mean} : ℝ) := by",
             "  calc",
             "    _ = (Numeric.SRBlock.biasSign order : ℝ)*(blocks : ℝ)/2 :=",
             "      SRGeneralInput.roundingError_mean source_bound (by decide)",
             "    _ = _ := by norm_num [blocks,order,Numeric.SRBlock.biasSign]",
             "theorem ensemble_variance_checked :",
             f"    (EntropyVector.seedProgram sourceCount).expect (fun source => ({center})^2) = ({variance} : ℝ) := by"]
    if order == 1:
        lines += ["  have hs : (Numeric.SRBlock.biasSign order : ℝ) = 1 := by norm_num [order,Numeric.SRBlock.biasSign]",
                  "  rw [hs,one_mul]", "  calc",
                  "    _ = (blocks : ℝ) := SRGeneralInput.one_centered_second_moment source_bound",
                  "    _ = _ := by norm_num [blocks]"]
    else:
        lines += ["  calc", "    _ = (blocks : ℝ)*((order : ℝ)+1)/4 :=",
                  "      SRGeneralInput.centered_second_moment source_bound (by decide)",
                  "    _ = _ := by norm_num [blocks,order]"]
    lines += ["theorem ensemble_mse_checked :",
              f"    (EntropyVector.seedProgram sourceCount).expect (fun source => SRGeneralInput.roundingError source_bound source^2) = ({mse} : ℝ) := by",
              "  calc"]
    if order == 1:
        lines += ["    _ = (blocks : ℝ)^2/4+(blocks : ℝ) := SRGeneralInput.one_error_second_moment source_bound"]
    else:
        lines += ["    _ = ((blocks : ℝ)^2+(blocks : ℝ)*((order : ℝ)+1))/4 :=",
                  "      SRGeneralInput.error_second_moment_exact source_bound (by decide)"]
    lines += ["    _ = _ := by norm_num [blocks,order]", "theorem cantelli_probability_checked :",
              f"    ({cantelli} : ℝ) ≤", *probability, "      := by", "  calc"]
    if order == 1:
        lines += ["    _ = (blocks : ℝ)/((blocks : ℝ)+16) := by norm_num [blocks]",
                  "    _ ≤ _ := SRGeneralInput.one_linear_error_probability_cantelli source_bound (by decide)"]
    else:
        lines += ["    _ = (blocks : ℝ)/((blocks : ℝ)+4*((order : ℝ)+1)) := by norm_num [blocks,order]",
                  "    _ ≤ _ := SRGeneralInput.linear_error_probability_cantelli source_bound (by decide) (by decide)"]
    fourth = report["ensemble_centered_fourth_moment_exact"]
    fourth_bound = Fraction(report["linear_loss_probability_fourth_lower_bound_exact"]) if fourth is not None else Fraction(0)
    if fourth is not None:
        fourth = Fraction(fourth)
        lines += ["theorem ensemble_fourth_checked :",
                  f"    (EntropyVector.seedProgram sourceCount).expect (fun source => ({center})^4) = ({fourth} : ℝ) := by"]
        if order == 1:
            lines += ["  have hs : (Numeric.SRBlock.biasSign order : ℝ) = 1 := by norm_num [order,Numeric.SRBlock.biasSign]",
                      "  rw [hs,one_mul]", "  calc",
                      "    _ = 3*(blocks : ℝ)^2-2*(blocks : ℝ) := SRGeneralInput.one_centered_fourth_moment source_bound"]
        else:
            lines += ["  calc", "    _ = (3*((blocks : ℝ)*((order : ℝ)+1))^2-2*(blocks : ℝ)*((order : ℝ)+1))/16 :=",
                      "      SRGeneralInput.centered_fourth_moment source_bound (by decide)"]
        lines += ["    _ = _ := by norm_num [blocks,order]", "theorem fourth_probability_checked :",
                  f"    ({fourth_bound} : ℝ) ≤", *probability, "      := by", "  calc"]
        if order == 1:
            lines += ["    _ = 1-(3*(blocks : ℝ)^2-2*(blocks : ℝ))/((blocks : ℝ)/4)^4 := by norm_num [blocks]",
                      "    _ ≤ _ := SRGeneralInput.one_linear_error_probability_fourth source_bound (by decide)"]
        else:
            lines += ["    _ = 1-(3*((blocks : ℝ)*((order : ℝ)+1))^2-2*(blocks : ℝ)*((order : ℝ)+1))/(16*((blocks : ℝ)/4)^4) := by norm_num [blocks,order]",
                      "    _ ≤ _ := SRGeneralInput.linear_error_probability_fourth source_bound (by decide) (by decide)"]
    else:
        lines += ["theorem fourth_probability_checked :", "    (0 : ℝ) ≤", *probability, "      := by",
                  f"  exact (show (0 : ℝ) ≤ ({cantelli} : ℝ) by norm_num).trans cantelli_probability_checked"]
    lines += ["theorem sharp_probability_checked :", f"    ({sharp} : ℝ) ≤", *probability, "      := by",
              "  calc", f"    _ = max ((1 : ℝ)/(2*(order : ℝ)+3)) (max ({cantelli} : ℝ) ({fourth_bound} : ℝ)) := by norm_num [order]",
              "    _ ≤ _ := max_le (SRGeneralInput.linear_error_probability source_bound (by decide) (by decide))",
              "      (max_le cantelli_probability_checked fourth_probability_checked)"]
    return lines


def witness(report: dict, namespace: str) -> str:
    blocks, order = report["blocks"], report["independence_order"]
    words = list(map(int, report["seed_words"]))
    digits = list(map(int, report["source_codec_digits"]))
    offset = Fraction(report["result_exact"])-BASE
    count = source_count(blocks, order)
    require(1 <= blocks <= 128 and 1 <= order <= 16 and count <= 512 and len(words) == count
            and all(0 <= word <= MASK for word in words), "k-wise SR execution exceeds its concrete checking profile")
    require(len(digits) == count*2 and all(0 <= digit < 1 << 32 for digit in digits)
            and offset.denominator == 1 and 0 <= offset <= blocks*(order+1) and offset.numerator % 2 == 0,
            "invalid SR codec or stored result representation")
    offset = offset.numerator
    bits = int(report["result_bits"])
    require(0 <= bits <= MASK, "invalid binary64 result bits")
    value = Fraction(report["result_exact"])
    exact = Fraction(report["exact_result"])
    word_text, digit_text = ",".join(map(str, words)), ",".join(map(str, digits))
    lines = ["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.", "module",
             "public import Stochastic.Research.SRGeneralOrderOne",
             "@[expose] public section", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 16000000", "set_option exponentiation.threshold 2048",
             f"namespace {namespace}", "open Stochastic", "open Stochastic.Numeric.SRIEEE",
             "open FloatLib.Floats.Formats.BinaryInterchange",
             f"def blocks : Nat := {blocks}", f"def order : Nat := {order}", f"def sourceCount : Nat := {count}",
             "theorem source_bound : blocks*(order+1) ≤ sourceCount*2 := by decide",
             "theorem horizon : 2*(blocks*(order+1))+order+4 < base := by decide",
             f"def sourceWords : Array UInt64 := #[{word_text}]",
             f"def words (i : Fin sourceCount) : UInt64 := sourceWords[i.val]'(by change i.val < {count}; exact i.isLt)",
             "theorem source_codec_checked :",
             "    List.ofFn (fun i : Fin (sourceCount*2) => (BinaryGenerator.wordEquiv sourceCount words i).val) =",
             f"      [{digit_text}] := by with_unfolding_all decide",
             f"theorem additions_checked : (order+2)*blocks = {report['additions']} := by decide",
             f"def observedOffset : Nat := {offset}", "theorem offset_bound : observedOffset < base := by decide",
             f"theorem units_checked : SRGeneralInput.totalUnits source_bound words = {offset//2} := by",
             "  with_unfolding_all decide",
             "theorem model_result : SRGeneralInput.evaluate source_bound horizon words = some (small observedOffset) := by",
             "  have hoff : 2*SRGeneralInput.totalUnits source_bound words = observedOffset :=",
             "    (congrArg (fun n : Nat => 2*n) units_checked).trans (by with_unfolding_all decide)",
             "  exact (SRGeneralInput.evaluate_units source_bound horizon words).trans",
             "    (congrArg (fun n : Nat => some (small n)) hoff)",
             "theorem native_bits_checked :",
             "    (SRGeneralInput.evaluate source_bound horizon words).map",
             f"      (fun output => (Float.ofModel (Model.toFloatModel output)).toBits) = some ({bits} : UInt64) := by",
             "  calc",
             "    _ = (some (small observedOffset)).map",
             "        (fun output => (Float.ofModel (Model.toFloatModel output)).toBits) :=",
             "      congrArg (fun output => output.map (fun value => (Float.ofModel (Model.toFloatModel value)).toBits)) model_result",
             "    _ = _ := by",
             "      change some ((Float.ofModel (Model.toFloatModel (small observedOffset))).toBits) = _",
             "      rw [small_native_bits observedOffset offset_bound]",
             "      with_unfolding_all decide",
             "theorem rational_result_checked :",
             f"    (SRGeneralInput.evaluate source_bound horizon words).bind Model.toRat? = some ({value} : ℚ) := by",
             "  calc",
             "    _ = Model.toRat? (small observedOffset) :=",
             "      congrArg (fun output => output.bind Model.toRat?) model_result",
             "    _ = _ := (small_rat observedOffset offset_bound).trans (by with_unfolding_all decide)",
             "theorem error_checked :",
             "    ((SRGeneralInput.evaluate source_bound horizon words).bind Model.toRat?).map",
             f"      (fun value => value-({exact} : ℚ)) = some ({report['error_exact']} : ℚ) := by",
             "  calc",
             f"    _ = (some ({value} : ℚ)).map (fun value => value-({exact} : ℚ)) :=",
             f"      congrArg (fun output => output.map (fun value => value-({exact} : ℚ))) rational_result_checked",
             "    _ = _ := by with_unfolding_all decide"]
    lines += statistical_witness_lines(report)+[f"end {namespace}"]
    return "\n".join(lines)+"\n"


def certify_kwise(blocks: int, order: int, words: list[int], label: str) -> dict:
    captured = capture_native_inputs(label)
    result = process([str(ROOT/".lake/build/bin/provenchance"), "sr-kwise-counterexample", "--blocks", str(blocks),
                      "--order", str(order), "--seed-words", ",".join(map(str, words)), "--json"], quiet=True)
    require(result.returncode == 0, f"native k-wise SR execution failed: {result.stderr}")
    report = json.loads(result.stdout)
    check_output(report, blocks, order, words)
    WORK.mkdir(parents=True, exist_ok=True)
    trace = WORK/f"{label}.trace.json"
    trace.write_text(result.stdout)
    trace_hash = sha256(trace)
    altered_output, altered_source, altered_count = deepcopy(report), deepcopy(report), deepcopy(report)
    altered_output["result_bits"] = str(int(report["result_bits"]) ^ 1)
    altered_source["seed_words"][0] = str(words[0] ^ 1)
    altered_count["additions"] += 1
    altered_variance, altered_bound = deepcopy(report), deepcopy(report)
    altered_variance["ensemble_centered_variance_exact"] = str(Fraction(report["ensemble_centered_variance_exact"])+1)
    altered_bound["linear_loss_probability_sharp_lower_bound_exact"] = str(Fraction(report["linear_loss_probability_sharp_lower_bound_exact"])+1)
    namespace = "SRKwiseExecution_"+label.replace("-", "_")
    negatives = {"altered_output": witness(altered_output, namespace+"Bad"),
                 "altered_source_words": witness(altered_source, namespace+"Bad"),
                 "altered_operation_count": witness(altered_count, namespace+"Bad"),
                 "altered_variance": witness(altered_variance, namespace+"Bad"),
                 "altered_statistical_bound": witness(altered_bound, namespace+"Bad")}
    certificate = certify_source(witness(report, namespace), namespace, label, negatives)
    check_native_inputs(captured, trace, trace_hash)
    return {"label": label, "protocol": "block_xor_binary64_sr_v1", "algorithm": report["algorithm"],
            "blocks": blocks, "independence_order": order, "source_words": report["seed_words"],
            "source_codec_digits": report["source_codec_digits"], "result_bits": report["result_bits"],
            "result_exact": report["result_exact"], "error_exact": report["error_exact"],
            "native_trace_sha256": trace_hash, "independent_input_interpretation": True,
            **certificate, **captured}


def release_witnesses() -> list[dict]:
    cases = [(5, 1, 0, "sr-kwise-order-one"), (1, 3, 0, "sr-kwise-positive"), (5, 4, MASK, "sr-kwise-negative"),
             (128, 4, 1, "sr-kwise-default")]
    return [certify_kwise(blocks, order, fixture_words(blocks, order, pattern), label)
            for blocks, order, pattern, label in cases]


if __name__ == "__main__":
    print(release_witnesses())
