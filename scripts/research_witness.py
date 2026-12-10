#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independently certify lossless native bit-sampler execution traces."""

from __future__ import annotations

import argparse
from copy import deepcopy

from bit_trace_tests import run_trace
from certify import WORK
from execution import capture_native_inputs, check_native_inputs, certify_source
from reference import MASK, bits
from verification import require, sha256


def bit_witness(report: dict, namespace: str) -> str:
    words = list(map(int, report["source_words"]))
    algorithm = report["algorithm"]
    budget, count = report["query_budget"], report["query_count"]
    requests = report["consumed_words"]
    require(algorithm in {"bernoulli", "ieee-prefix", "ieee-down", "ieee-nearest"}
            and 0 < count <= 1076 and budget <= 1075 and budget <= 64*len(words)
            and len(words) == 17 and 0 < requests <= len(words),
            "execution exceeds the bit-witness checking profile")
    offset, last = report["buffer"]["offset"], int(report["buffer"]["word_bits"])
    lines = ["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.", "module",
             "public import Stochastic.Sampling.IEEEBitSamplers",
             "public import Stochastic.Sampling.FloatBernoulli",
             "@[expose] public section", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 4000000", "set_option exponentiation.threshold 2048",
             f"namespace {namespace}", "open Stochastic",
             "def sourceWords : Array UInt64 := #[" + ", ".join(map(str, words)) + "]",
             f"def words (i : Fin {len(words)}) : UInt64 :=",
             f"  sourceWords[i.val]'(by change i.val < {len(words)}; exact i.isLt)",
             f"theorem budget : {budget} ≤ {len(words)}*64 := by decide"]
    if algorithm == "bernoulli":
        parameter = int(report["parameter"])
        require(0 <= parameter < 1 << 64, "invalid Bernoulli input bits")
        code = 0 if parameter == 1 << 63 else parameter
        lines += [f"def probability : Float := Float.ofBits {parameter}",
                  f"def code : Numeric.IEEEUnit.Code := ⟨{code}, by decide⟩",
                  "theorem parameter_decoded : FloatBernoulli.ofFloat probability = some code := by",
                  "  with_unfolding_all decide",
                  "def sampler : BitProgram Bool 1074 := BitBernoulli.floatSampler code",
                  f"def observed : Bool := {str(report['output']['boolean']).lower()}"]
    else:
        sampler = {"ieee-prefix": "IEEEPrefixProgram.uniform", "ieee-down": "IEEEBitSamplers.down",
                   "ieee-nearest": "IEEEBitSamplers.nearest"}[algorithm]
        lines += [f"def sampler : BitProgram Float {budget} := {sampler}",
                  f"def observed : Float := Float.ofBits {int(report['output']['float_bits'])}"]
    actual = "BitProgram.fromWords sampler budget words"
    if algorithm == "bernoulli":
        lines += [f"theorem executed : {actual} = (observed,{count}) := by",
                  "  with_unfolding_all decide"]
    else:
        if algorithm == "ieee-prefix":
            lines += ["theorem source_zero : ∀ i : Fin 17, words i = 0 := by with_unfolding_all decide",
                      f"theorem model_result : {actual} = (Float.ofBits 0,1074) := by",
                      "  have hw : words = (fun _ : Fin 17 => (0 : UInt64)) := funext source_zero",
                      "  unfold sampler", "  rw [hw]", "  exact IEEEPrefixProgram.fromWords_zero"]
        else:
            name = "down" if algorithm == "ieee-down" else "nearest"
            cost = 1074 if algorithm == "ieee-down" else 1075
            lines += ["theorem source_zero : ∀ i : Fin 17, words i = 0 := by with_unfolding_all decide",
                      f"theorem model_result : {actual} = (IEEEUniform.{name} words,{cost}) := by",
                      "  unfold sampler", f"  exact IEEEBitSamplers.fromWords_{name} words"]
        lines += [f"theorem output_bits : ({actual}).1.toBits = {int(report['output']['float_bits'])} := by"]
        if algorithm == "ieee-prefix":
            lines += ["  rw [model_result]", "  with_unfolding_all decide"]
        else:
            lines += ["  have hw : words = (fun _ : Fin 17 => (0 : UInt64)) := funext source_zero",
                      f"  have hz : (IEEEUniform.{name} words).toBits = 0 :=",
                      f"    (congrArg (fun source : EntropyVector.Words 17 => (IEEEUniform.{name} source).toBits) hw).trans",
                      f"      IEEEBitSamplers.{name}_zero_bits",
                      "  exact (congrArg (fun output : Float × Nat => output.1.toBits) model_result).trans hz"]
        lines += [
                  f"theorem query_count : ({actual}).2 = {count} := by",
                  "  exact congrArg Prod.snd model_result",
                  f"theorem executed : {actual} = (observed,{count}) := by",
                  "  apply Prod.ext",
                  "  · apply FloatBernoulli.bits_injective", "    exact output_bits",
                  "  · exact query_count"]
    lines += [f"def observedBuffer : BitProgram.Buffer := ⟨{last},⟨{offset},by decide⟩,{requests}⟩",
              "theorem final_state (source : Nat → UInt64)",
              f"    (hagrees : ∀ i : Fin {len(words)}, source i.val = words i) :",
              f"    BitProgram.tapeState source {count} = (observedBuffer,{requests}) := by",
              f"  have hlast := hagrees ⟨{requests-1},by decide⟩",
              "  with_unfolding_all",
              f"    change source {requests-1} = {last} at hlast",
              f"    change ((⟨source {requests-1},⟨{offset},by decide⟩,{requests}⟩ : BitProgram.Buffer),{requests}) = _",
              "  rw [hlast]", "  with_unfolding_all rfl",
              "theorem buffered_execution (source : Nat → UInt64)",
              f"    (hagrees : ∀ i : Fin {len(words)}, source i.val = words i) :",
              "    BitProgram.interpret (BitProgram.tapeBit source) sampler {} 0 =",
              f"      (((observed,{count}),observedBuffer),{requests}) := by",
              f"  have hr : BitProgram.run sampler (BitProgram.tapeBits source 0 {budget}) = (observed,{count}) := by",
              "    rw [BitProgram.tapeBits_agree words budget source hagrees]", "    exact executed",
              "  have h := BitProgram.interpret_tape sampler source 0",
              "  rw [BitProgram.tapeState_zero,hr] at h",
              "  simpa only [Nat.zero_add,final_state source hagrees] using h",
              "theorem request_budget (source : Nat → UInt64) :",
              f"    (BitProgram.interpret (BitProgram.tapeBit source) sampler {{}} 0).1.2.requests ≤ {len(words)} := by",
              "  exact BitProgram.interpret_words_requests sampler budget source",
              f"end {namespace}", ""]
    return "\n".join(lines)


def bit_output_control(report: dict, namespace: str) -> str:
    actual = f"Stochastic.BitProgram.fromWords {namespace}.sampler {namespace}.budget {namespace}.words"
    if report['algorithm'] == 'bernoulli':
        forged = str(not report['output']['boolean']).lower()
        claim = f"example : ({actual}).1 = {forged} := by\n  rw [{namespace}.executed]\n  rfl\n"
    else:
        forged = int(report['output']['float_bits']) ^ 1
        claim = f"example : ({actual}).1.toBits = {forged} := by\n  rw [{namespace}.output_bits]\n  rfl\n"
    return bit_witness(report, namespace) + '\n' + claim


def bit_query_cost_control(report: dict, namespace: str) -> str:
    """Check a false recorded cost after proving the actual complete execution."""
    return bit_witness(report, namespace) + "\n" + (
        f"example : (Stochastic.BitProgram.fromWords {namespace}.sampler "
        f"{namespace}.budget {namespace}.words).2 = {report['query_count'] + 1} := by\n"
        f"  rw [{namespace}.executed]\n  decide\n")


def certify_bit(algorithm: str, parameter: str, words: list[int], label: str) -> dict:
    captured = capture_native_inputs(label)
    WORK.mkdir(parents=True, exist_ok=True)
    trace_path = WORK / f"{label}.native-bit-trace.json"
    report = run_trace(algorithm, parameter, words, trace_path)
    trace_hash = sha256(trace_path)
    altered_source = deepcopy(report)
    altered_source["source_words"][0] = str(words[0] ^ 1)
    module = "BitExecution_" + label.replace("-", "_")
    negatives = {"altered_output": bit_output_control(report, module+"Bad"),
                 "altered_source_words": bit_witness(altered_source, module+"Bad"),
                 "altered_query_cost": bit_query_cost_control(report, module+"Bad")}
    certificate = certify_source(bit_witness(report, module), module, label, negatives)
    check_native_inputs(captured, trace_path, trace_hash)
    return {"label": label, "protocol": "buffered_fair_bits_v1", "algorithm": algorithm,
            "parameter": parameter, "source_words": report["source_words"],
            "query_budget": report["query_budget"], "query_count": report["query_count"],
            "consumed_words": report["consumed_words"], "output": report["output"],
            "buffer": report["buffer"], "native_trace_sha256": trace_hash,
            "independent_input_interpretation": True, **certificate, **captured}


def release_witnesses() -> list[dict]:
    zero, ones = [0]*17, [MASK]*17
    cases = [("bernoulli", str(bits(0.25)), zero, "bit-bernoulli-quarter"),
             ("bernoulli", "1", zero, "bit-bernoulli-subnormal"),
             ("bernoulli", str((1023 << 52)-1), ones, "bit-bernoulli-predecessor-one"),
             ("ieee-prefix", "unit", zero, "bit-ieee-prefix-subnormal"),
             ("ieee-down", "unit", zero, "bit-ieee-down-zero"),
             ("ieee-nearest", "unit", zero, "bit-ieee-nearest-zero")]
    return [certify_bit(*case) for case in cases]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--label", help="certify one of the fixed release fixtures")
    args = parser.parse_args()
    if args.label:
        zero, ones = [0]*17, [MASK]*17
        cases = {"quarter": ("bernoulli", str(bits(0.25)), zero, "bit-bernoulli-quarter"),
                 "subnormal": ("bernoulli", "1", zero, "bit-bernoulli-subnormal"),
                 "predecessor": ("bernoulli", str((1023 << 52)-1), ones, "bit-bernoulli-predecessor-one"),
                 "prefix": ("ieee-prefix", "unit", zero, "bit-ieee-prefix-subnormal"),
                 "down": ("ieee-down", "unit", zero, "bit-ieee-down-zero"),
                 "nearest": ("ieee-nearest", "unit", zero, "bit-ieee-nearest-zero")}
        require(args.label in cases, "unknown release fixture")
        print(certify_bit(*cases[args.label]))
    else:
        print(release_witnesses())
