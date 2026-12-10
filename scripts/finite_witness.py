#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independently certify observed finite-seed mean and SGD executions."""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import struct
import sys

from certify import WORK
from execution import capture_native_inputs, check_native_inputs, certify_source, run
from reference import MASK, PRIME, bits, finite_pair, next_word, simulate
from verification import ROOT, require, sha256


def rational_literal(text: str) -> str:
    value = Fraction(text)
    if value.denominator == 1:
        return f"({value.numerator} : ℚ)"
    return f"({value.numerator} / {value.denominator} : ℚ)"


def number_literal(number: dict) -> str:
    return f"⟨{rational_literal(number['reference'])}, Float.ofBits {int(number['float_bits'])}⟩"


def decoded_rational_expression(word: int) -> str:
    """Expose only the IEEE dyadic, then prove rational normalization algebraically."""
    exponent, mantissa = (word >> 52) & 2047, word & ((1 << 52) - 1)
    require(exponent != 2047, "a non-finite word cannot have a rational decoding")
    if exponent:
        mantissa += 1 << 52
        power = exponent - 1075
    else:
        power = -1074
    if mantissa == 0:
        return "(0 : ℚ)"
    magnitude = (f"(({mantissa} : ℚ) / 2 ^ {-power})" if power < 0 else
                 f"(({mantissa} : ℚ) * 2 ^ {power})")
    return f"(-{magnitude})" if word >> 63 else magnitude


def lean_witness(report: dict, namespace: str) -> str:
    n, m = report["samples"], len(report["input_float_bits"])
    algorithm = report["algorithm"]
    require(algorithm in {"mean", "sgd"} and 0 < n <= 4096 and 0 < m <= 4096,
            "execution proof exceeds its checking profile")
    data = [{"reference": q, "float_bits": word}
            for q, word in zip(report["input_rationals"], report["input_float_bits"])]
    lines = ["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.", "module",
             "public import Stochastic.SGD.FiniteSeed", "@[expose] public section",
             f"namespace {namespace}", "open Stochastic",
             "def inputData : Array Input.Number := #[" + ", ".join(map(number_literal, data)) + "]",
             f"def data (i : Fin {m}) : Input.Number := inputData[i.val]'(by change i.val < {m}; exact i.isLt)",
             f"theorem positive : 0 < {m} := by norm_num",
             f"theorem horizon : {n} ≤ Seed64.prime := by norm_num [Seed64.prime]",
             f"def seed : UInt64 := {int(report['seed'])}",
             f"theorem first_word : Generator.next ⟨seed⟩ = ({int(report['first_word'])},",
             f"    ⟨{int(report['next_generator_state'])}⟩) := by with_unfolding_all rfl",
             f"def initial : Input.Number := {number_literal(report['initial'])}"]
    if report["output_bits"] is None:
        lines += [f"def observed : Numeric.Total := .exact {rational_literal(report['reference'])}"]
    else:
        word = int(report["output_bits"])
        represented = rational_literal(report["represented"])
        reference = rational_literal(report["reference"])
        normalization = ["  rfl"] if word & ((1 << 63) - 1) == 0 else ["  norm_num"]
        lines += [f"theorem decoding : Numeric.rationalValue (Float.ofBits {word}) = some {represented} := by",
                  f"  change some {decoded_rational_expression(word)} = some {represented}", *normalization,
                  f"def observed : Numeric.Total := .floating ⟨Float.ofBits {word}, {reference}, {represented}, decoding⟩"]
    actual = (f"FiniteMean.evaluate {n} horizon {m} positive data seed" if algorithm == "mean" else
              f"FiniteSGD.evaluate {n} horizon {m} positive data initial seed")
    if report["extract_pair"] is None:
        require(report["states"] == [] and report["final_number"] is None, "malformed seed fallback trace")
        lines += ["theorem decoded : Seed64.extract seed = none := by with_unfolding_all rfl",
                  f"theorem execution : {actual} = observed := by",
                  f"  rw [{('FiniteMean' if algorithm == 'mean' else 'FiniteSGD')}.evaluate,",
                  "    Seed64.resolve_none _ _ (Seed64.extract seed) decoded]", "  with_unfolding_all rfl"]
    else:
        a, b = map(int, report["extract_pair"])
        require(len(report["states"]) == n, "incomplete native counter trace")
        lines += [f"def pair : Fin Seed64.prime × Fin Seed64.prime := (⟨{a}, by norm_num [Seed64.prime]⟩, ⟨{b}, by norm_num [Seed64.prime]⟩)",
                  "theorem decoded : Seed64.extract seed = some pair := by with_unfolding_all rfl"]
        if algorithm == "mean":
            lines += ["theorem fold_step (count counter : Nat) (bound : counter + (count+1) ≤ Seed64.prime)",
                      "    (state : Input.Number) :",
                      "    PairwiseGenerator.foldCounters MeanOps.audited (Residue.expand positive data) pair",
                      "      (count+1) counter bound state =",
                      "    PairwiseGenerator.foldCounters MeanOps.audited (Residue.expand positive data) pair",
                      "      count (counter+1) (by omega) (MeanOps.audited.add state",
                      "        (Residue.expand positive data (PairwiseGenerator.index pair ⟨counter, by omega⟩))) := by rfl"]
        else:
            lines += ["theorem fold_step (count counter : Nat) (bound : counter + (count+1) ≤ Seed64.prime)",
                      "    (state : Nat × Input.Number) :",
                      "    CounterLoop.fold (SGD.step GradientOps.audited (Residue.expand positive data)) pair",
                      "      (count+1) counter bound state =",
                      "    CounterLoop.fold (SGD.step GradientOps.audited (Residue.expand positive data)) pair",
                      "      count (counter+1) (by omega) (SGD.step GradientOps.audited (Residue.expand positive data)",
                      "        state (PairwiseGenerator.index pair ⟨counter, by omega⟩)) := by rfl"]
        states = [report["initial"]] + [state["value"] for state in report["states"]]
        for i, state in enumerate(states):
            lines += [f"def s{i} : Input.Number := {number_literal(state)}"]
        for i, state in enumerate(report["states"]):
            index = int(state["index"])
            lines += [f"theorem index{i} : PairwiseGenerator.index pair ⟨{i}, by norm_num [Seed64.prime]⟩ = ⟨{index}, by norm_num [Seed64.prime]⟩ := by with_unfolding_all rfl"]
            if algorithm == "mean":
                lines += [f"theorem transition{i} : MeanOps.audited.add s{i}",
                          f"    (Residue.expand positive data (PairwiseGenerator.index pair ⟨{i}, by norm_num [Seed64.prime]⟩)) = s{i+1} := by",
                          f"  rw [index{i}]", "  with_unfolding_all rfl"]
            else:
                lines += [f"theorem transition{i} : SGD.step GradientOps.audited (Residue.expand positive data)",
                          f"    ({i}, s{i}) (PairwiseGenerator.index pair ⟨{i}, by norm_num [Seed64.prime]⟩) = ({i+1}, s{i+1}) := by",
                          f"  rw [index{i}]", "  with_unfolding_all rfl"]
        def fold(count: int, counter: int, initial: str) -> str:
            if algorithm == "mean":
                return ("PairwiseGenerator.foldCounters MeanOps.audited (Residue.expand positive data) pair "
                        f"{count} {counter} (by norm_num [Seed64.prime]) {initial}")
            return ("CounterLoop.fold (SGD.step GradientOps.audited (Residue.expand positive data)) pair "
                    f"{count} {counter} (by norm_num [Seed64.prime]) {initial}")
        final = f"s{n}" if algorithm == "mean" else f"({n}, s{n})"
        last_initial = final
        lines += [f"theorem checked{n} : {fold(0, n, last_initial)} = {final} := by rfl"]
        for i in reversed(range(n)):
            if algorithm == "mean":
                initial = f"s{i}"
                next_state = (f"(MeanOps.audited.add s{i} (Residue.expand positive data "
                              f"(PairwiseGenerator.index pair ⟨{i}, by norm_num [Seed64.prime]⟩)))")
                state_type = "Input.Number"
            else:
                initial = f"({i}, s{i})"
                next_state = (f"(SGD.step GradientOps.audited (Residue.expand positive data) ({i}, s{i}) "
                              f"(PairwiseGenerator.index pair ⟨{i}, by norm_num [Seed64.prime]⟩))")
                state_type = "Nat × Input.Number"
            lines += [f"theorem checked{i} : {fold(n-i, i, initial)} = {final} := by",
                      f"  have unfold_step : {fold(n-i, i, initial)} = {fold(n-i-1, i+1, next_state)} := by",
                      f"    exact fold_step {n-i-1} {i} (by norm_num [Seed64.prime]) {initial}",
                      f"  exact unfold_step.trans ((congrArg (fun value : {state_type} =>",
                      f"    {fold(n-i-1, i+1, 'value')}) transition{i}).trans checked{i+1})"]
        lines += [f"def finalNumber : Input.Number := {number_literal(report['final_number'])}"]
        if report["output_bits"] is None:
            lines += ["theorem nonfinite : Numeric.rationalValue finalNumber.floating = none := by with_unfolding_all rfl",
                      "theorem total_checked : Numeric.total finalNumber = observed := by",
                      "  rw [Numeric.total_of_nonfinite finalNumber nonfinite]", "  with_unfolding_all rfl"]
        else:
            lines += ["theorem total_checked : Numeric.total finalNumber = observed := by",
                      f"  exact Numeric.total_of_decoding finalNumber {rational_literal(report['represented'])} decoding"]
        if algorithm == "mean":
            lines += ["theorem initial_zero : MeanOps.audited.zero = s0 := by with_unfolding_all rfl",
                      f"theorem divided : MeanOps.audited.divideByNat s{n} {n} = finalNumber := by with_unfolding_all rfl",
                      f"theorem execution : {actual} = observed := by",
                      "  rw [FiniteMean.evaluate, Seed64.resolve_some _ _ (Seed64.extract seed) pair decoded,",
                      "    PairwiseGenerator.evaluate, initial_zero, checked0, divided]", "  exact total_checked"]
        else:
            lines += ["theorem initial_state : initial = s0 := by with_unfolding_all rfl",
                      f"theorem final_number : s{n} = finalNumber := by with_unfolding_all rfl",
                      f"theorem execution : {actual} = observed := by",
                      "  rw [FiniteSGD.evaluate, Seed64.resolve_some _ _ (Seed64.extract seed) pair decoded,",
                      "    FiniteSGD.fixed, initial_state, checked0, final_number]", "  exact total_checked"]
    lines += [f"theorem reference_exact : ({actual}).reference = {rational_literal(report['reference'])} := by",
              "  rw [execution]", "  with_unfolding_all rfl",
              f"theorem represented_exact : ({actual}).represented = {rational_literal(report['represented'])} := by",
              "  rw [execution]", "  with_unfolding_all rfl",
              f"theorem radius_exact : ({actual}).radius = {rational_literal(report['radius'])} := by",
              "  rw [execution]", "  norm_num [observed, Numeric.Total.radius, Numeric.Certificate.radius]",
              f"end {namespace}", ""]
    return "\n".join(lines)


def lean_negative_witness(report: dict, module: str, control: str) -> str:
    """Reject a forged observation using the checked execution, without broken helpers."""
    require(control in {"altered_output", "altered_generator_state"},
            "unrecognized finite execution negative control")
    lines = ["-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.", "module",
             f"public import {module}", "@[expose] public section",
             f"namespace {module}Bad", f"open Stochastic {module}"]
    if control == "altered_output":
        actual = (f"FiniteMean.evaluate {report['samples']} horizon "
                  f"{len(report['input_float_bits'])} positive data seed"
                  if report["algorithm"] == "mean" else
                  f"FiniteSGD.evaluate {report['samples']} horizon "
                  f"{len(report['input_float_bits'])} positive data initial seed")
        if report["output_bits"] is None:
            changed = Fraction(report["reference"]) + 1
            projection, checked_projection = "reference", "reference_exact"
        else:
            changed_word = int(report["output_bits"]) ^ 1
            changed = Fraction.from_float(struct.unpack("<d", struct.pack("<Q", changed_word))[0])
            require(changed != Fraction(report["represented"]),
                    "altered output must change the represented value")
            projection, checked_projection = "represented", "represented_exact"
        lines += [f"theorem forged_output : ({actual}).{projection} = "
                  f"{rational_literal(str(changed))} := by",
                  f"  rw [{module}.{checked_projection}]", "  with_unfolding_all rfl"]
    else:
        changed_state = int(report["next_generator_state"]) ^ 1
        lines += [f"theorem forged_generator_state : Generator.next ⟨seed⟩ = "
                  f"({int(report['first_word'])}, ⟨{changed_state}⟩) := by",
                  f"  rw [{module}.first_word]", "  with_unfolding_all rfl"]
    lines += [f"end {module}Bad", ""]
    return "\n".join(lines)


def certify_witness(input_path: Path, samples: int, seed: int, label: str, *,
                    algorithm: str = "mean", initial: str = "0") -> dict:
    captured = capture_native_inputs(label, input_path=input_path,
                                     executables=("provenchance", "stochastic_export"))
    WORK.mkdir(parents=True, exist_ok=True)
    before = sha256(input_path)
    trace_path = WORK / f"{label}.execution.json"
    exporter = str(ROOT / ".lake/build/bin/stochastic_export")
    args = [exporter, f"--trace-finite-{algorithm}", str(input_path), str(samples), str(seed)]
    if algorithm == "sgd":
        args.append(initial)
    run(args + [str(trace_path)])
    report = json.loads(trace_path.read_text())
    require(report["schema_version"] == 1 and report["rng_protocol"] == "finite_seed_v1"
            and report["native_runner_agreement"] is True and report["samples"] == samples
            and report["seed"] == str(seed) and report["algorithm"] == algorithm, "invalid finite-seed native trace")
    rows = [line.strip() for line in input_path.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    require([str(bits(float(row))) for row in rows] == report["input_float_bits"]
            and [Fraction(row) for row in rows] == list(map(Fraction, report["input_rationals"])),
            "native input disagrees with an independent exact decimal and IEEE interpretation")
    word, state = next_word(seed)
    pair = finite_pair(seed)
    require(int(report["first_word"]) == word and int(report["next_generator_state"]) == state
            and report["extract_pair"] == (None if pair is None else list(map(str, pair))),
            "native seed extraction disagrees with the independently specified word protocol")
    expected = simulate(list(map(Fraction, rows)), samples=samples, seed=seed, algorithm=algorithm,
                        backend="certified", initial=Fraction(initial))
    require(Fraction(report["reference"]) == expected["reference"]
            and Fraction(report["represented"]) == expected["represented"]
            and Fraction(report["radius"]) == expected["radius"]
            and report["output_bits"] == (None if expected["bits"] is None else str(expected["bits"])),
            "native output disagrees with independent chronological arithmetic")
    if pair is not None:
        for i, recorded in enumerate(report["states"]):
            require(recorded["counter"] == i and recorded["index"] == (pair[0]*i+pair[1]) % PRIME
                    and recorded["row"] == recorded["index"] % len(rows), "malformed counter or data-row trace")
    cli_args = [str(ROOT / ".lake/build/bin/provenchance"), algorithm, str(input_path), "--samples", str(samples),
                "--seed", str(seed), "--backend", "certified", "--rng", "finite-seed", "--json"]
    if algorithm == "sgd":
        cli_args += ["--initial", initial]
    observed = json.loads(run(cli_args).stdout)
    require(observed["reference_estimate_exact"] == report["reference"]
            and observed["returned_value_exact"] == report["represented"]
            and observed["arithmetic_error_exact"] == report["radius"]
            and observed.get("float_bits") == report["output_bits"], "CLI output does not match the native trace")
    module = "StochasticFiniteExecutionWitness" + "".join(part.title() for part in label.split("-"))
    trace_hash = sha256(trace_path)
    certified = certify_source(lean_witness(report, module), module, label,
                               {control: lean_negative_witness(report, module, control)
                                for control in ("altered_output", "altered_generator_state")})
    require(before == sha256(input_path), "input changed during execution certification")
    check_native_inputs(captured, trace_path, trace_hash, input_path=input_path)
    return {"label": label, "protocol": "finite_seed_v1", "algorithm": algorithm,
            "input_sha256": before, "samples": samples, "seed": str(seed), "initial_exact": str(Fraction(initial)),
            "input_observations": len(rows), "output_bits": report["output_bits"],
            "final_generator_state": report["next_generator_state"], "chronological_instructions": len(report["states"]),
            "seed_fallback": pair is None, "numerical_fallback": expected["numerical_fallback"],
            "reference_exact": report["reference"], "represented_exact": report["represented"],
            "radius_exact": report["radius"], "native_trace_sha256": trace_hash,
            "independent_input_interpretation": True, **certified, **captured}


def release_witnesses() -> list[dict]:
    examples = ROOT / "examples"
    cases = [("observations.txt", 1000, 42, "finite-mean-default-thousand", "mean", "0"),
             ("observations.txt", 6, 42, "finite-mean-six", "mean", "0"),
             ("observations.txt", 8, 0, "finite-mean-eight", "mean", "0"),
             ("observations.txt", 12, MASK, "finite-mean-twelve", "mean", "0"),
             ("two-observations.txt", 2, 3558559446808474027, "finite-seed-fallback", "mean", "0"),
             ("numerical-overflow.txt", 2, 42, "finite-mean-overflow", "mean", "0"),
             ("observations.txt", 1000, 42, "finite-sgd-default-thousand", "sgd", "0"),
             ("observations.txt", 6, 42, "finite-sgd-six", "sgd", "100"),
             ("unit-observation.txt", 1, 42, "finite-sgd-cancellation", "sgd", "1e16"),
             ("numerical-overflow.txt", 1, 42, "finite-sgd-overflow", "sgd", "-1e308")]
    return [certify_witness(examples / file, samples, seed, label, algorithm=algorithm, initial=initial)
            for file, samples, seed, label, algorithm, initial in cases]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--samples", type=int, default=8)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--algorithm", choices=("mean", "sgd"), default="mean")
    parser.add_argument("--initial", default="0")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    try:
        require(0 < args.samples <= 4096 and 0 <= args.seed <= MASK, "invalid execution proof sample count or seed")
        result = certify_witness(args.input.resolve(), args.samples, args.seed, "finite-user",
                                 algorithm=args.algorithm, initial=args.initial)
        if args.report:
            args.report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    except (RuntimeError, OSError, ValueError, KeyError) as error:
        print(f"FINITE EXECUTION CERTIFICATION FAILED: {error}", file=sys.stderr)
        sys.exit(1)
