#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact binary64/GF32 replay of fixed-vector stochastic rounding."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import json
import random
import tempfile

from binary64_reference import decode
from even_tests import coefficients, field_value
from reference import MASK
from schema import validate
from verification import ROOT, process, require

CARDINAL = 1 << 32
SIGN = 1 << 63
MAX_FINITE = 0x7FEFFFFFFFFFFFFF


def power(exponent: int) -> Fraction:
    return Fraction(1 << exponent) if exponent >= 0 else Fraction(1, 1 << -exponent)


def endpoints(value: Fraction) -> tuple[int, int, Fraction]:
    """Compute adjacent binary64 encodings by exact integer division."""
    magnitude = abs(value)
    require(magnitude <= decode(MAX_FINITE), "input exceeds the finite binary64 range")
    if not magnitude:
        return 0, 0, Fraction(0)
    if magnitude < power(-1022):
        units = magnitude / power(-1074)
        lower = units.numerator // units.denominator
    else:
        exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
        if magnitude < power(exponent):
            exponent -= 1
        units = magnitude / power(exponent - 52)
        significand = units.numerator // units.denominator
        lower = ((exponent + 1023) << 52) + significand - (1 << 52)
    upper = lower if decode(lower) == magnitude else lower + 1
    probability = (Fraction(0) if upper == lower else
                   (magnitude - decode(lower)) / (decode(upper) - decode(lower)))
    sign = SIGN if value < 0 else 0
    return lower | sign, upper | sign, probability


def replay(values: list[Fraction], weights: list[Fraction], words: list[int], moment: int,
           threshold: Fraction) -> dict:
    require(moment % 2 == 0 and len(words) == moment // 2 and len(values) == len(weights),
            "invalid independent replay arguments")
    coefs = coefficients(words)
    samples = [field_value(coefs, i) for i in range(len(values))]
    lowers, uppers, probabilities, executed, outputs, gaps, drifts = [], [], [], [], [], [], []
    for value, word in zip(values, samples):
        lower, upper, probability = endpoints(value)
        count = probability.numerator * CARDINAL // probability.denominator
        actual = Fraction(count, CARDINAL)
        output = upper if CARDINAL - count <= word else lower
        gap = abs(decode(upper) - decode(lower))
        drift = (actual - probability) * (decode(upper) - decode(lower))
        require(abs(drift) <= gap / CARDINAL and abs(decode(output) - value) <= gap,
                "independent finite-word drift or pointwise bound failed")
        lowers.append(lower); uppers.append(upper); probabilities.append(probability)
        executed.append(actual); outputs.append(output); gaps.append(gap); drifts.append(drift)
    error = sum((weight * (decode(output) - value)
                 for weight, output, value in zip(weights, outputs, values)), Fraction())
    mean = sum((weight * drift for weight, drift in zip(weights, drifts)), Fraction())
    allowance = sum((abs(weight) * gap / CARDINAL for weight, gap in zip(weights, gaps)), Fraction())
    energy = sum((weight**2 * gap**2 for weight, gap in zip(weights, gaps)), Fraction())
    m = moment // 2
    bound = 2 * (6*m)**m * energy**m
    return {"generator_coefficients": list(map(str, coefs)), "sample_words": list(map(str, samples)),
            "input_exact": list(map(str, values)), "weights_exact": list(map(str, weights)),
            "output_bits": list(map(str, outputs)), "output_exact": list(map(str, map(decode, outputs))),
            "magnitude_lower_bits": list(map(str, lowers)), "magnitude_upper_bits": list(map(str, uppers)),
            "endpoint_gaps_exact": list(map(str, gaps)),
            "ideal_magnitude_upper_probabilities_exact": list(map(str, probabilities)),
            "executed_magnitude_upper_probabilities_exact": list(map(str, executed)),
            "coordinate_drift_exact": list(map(str, drifts)),
            "weighted_error_exact": str(error), "weighted_error_mean_exact": str(mean),
            "finite_word_drift_allowance_exact": str(allowance), "squared_gap_energy_exact": str(energy),
            "centered_even_moment_upper_bound_exact": str(bound), "requested_threshold_exact": str(threshold),
            "error_threshold_exact": str(threshold+allowance),
            "error_probability_upper_bound_exact": str(min(1, bound/threshold**moment)),
            "threshold_exceeded": threshold+allowance <= abs(error)}


def check_output(report: dict, values: list[Fraction], weights: list[Fraction], words: list[int],
                 moment: int, threshold: Fraction, explicit: bool = True) -> None:
    validate(report, "sr-vector-output.schema.json")
    require(report["rows"] == len(values) and report["maximal_moment"] == moment and
            report["independence_order"] == moment and report["key_bits"] == 32*moment,
            "incorrect vector, degree, or complete-key accounting")
    require(report["seed_words"] == list(map(str, words)) and
            report["seed_source"] == ("explicit_word_vector" if explicit else "system_entropy"),
            "incorrect actual source word reporting")
    for key, expected in replay(values, weights, words, moment, threshold).items():
        require(report[key] == expected, f"fixed-vector exact replay differs at {key}")


def run() -> int:
    executable = str(ROOT / ".lake/build/bin/provenchance")
    rng = random.Random(20261201)
    cases = []
    cases.append(("exact", [Fraction(0), Fraction(1), Fraction(-1), decode(1), decode(MAX_FINITE)],
                  [Fraction(1)]*5, 4, [0, 0], Fraction(1, 10**12)))
    cases.append(("fractions", [Fraction(1, 3), Fraction(-1, 3), Fraction(1, 10), Fraction(-7, 11)],
                  [Fraction(1), Fraction(-2), Fraction(3, 7), Fraction(0)], 4, [MASK, 17], Fraction(1, 10**16)))
    cases.append(("subnormals", [power(-1100), -power(-1110), power(-1022)-power(-1075), power(-1075)],
                  [Fraction(1), Fraction(3), Fraction(-2), Fraction(1)], 6, [MASK]*3, power(-1080)))
    cases.append(("binades", [power(e)+power(e-54) for e in [-1022, -53, 0, 52, 970]],
                  [Fraction(1)]*5, 8, [0, MASK, 17, 91], Fraction(1)))
    for moment in range(4, 33, 2):
        cases.append((f"order-{moment}", [Fraction(1, 3), Fraction(-4, 7), Fraction(5, 9)],
                      [Fraction(2), Fraction(-3), Fraction(1, 2)], moment,
                      [MASK-i for i in range(moment//2)], Fraction(1, 10**15)))
    for case in range(16):
        values = [Fraction(rng.randrange(-10000, 10001), rng.choice([3, 7, 11, 13, 31])) for _ in range(64)]
        weights = [Fraction(rng.randrange(-9, 10), rng.choice([1, 2, 3, 5])) for _ in values]
        cases.append((f"vector-{case}", values, weights, 4, [rng.getrandbits(64) for _ in range(2)],
                      Fraction(1, 10**13)))
    with tempfile.TemporaryDirectory(prefix="sr-vector-tests-", dir=ROOT / ".lake") as directory:
        path = Path(directory)/"input.txt"
        for label, values, weights, moment, words, threshold in cases:
            path.write_text("# exact fixed vector\n" + "\n".join(f"{x},{w}" for x,w in zip(values,weights))+"\n")
            args = [executable,"sr-vector",str(path),"--moment",str(moment),"--threshold",str(threshold),
                    "--seed-words",",".join(map(str,words)),"--json"]
            result = process(args,quiet=True)
            require(result.returncode == 0 and not result.stderr, f"{label} failed: {result.stderr}")
            check_output(json.loads(result.stdout), values, weights, words, moment, threshold)
        path.write_text("-0\n1/3\n-1/7,2\n")
        result = process([executable,"sr-vector",str(path),"--json"],quiet=True)
        require(result.returncode == 0 and not result.stderr, "system-source vector failed")
        output=json.loads(result.stdout)
        check_output(output,[Fraction(0),Fraction(1,3),Fraction(-1,7)],
                     [Fraction(1),Fraction(1),Fraction(2)],list(map(int,output['seed_words'])),
                     4,Fraction(1,10**12),False)
        invalid = [([],""),([],"# no data\n"),([],"nan\n"),([],"1/0\n"),([],"1,2,3\n"),
                   ([],"1e309\n"),([],"1,"+str(1<<4096)+"\n"),([],"1/2,\n"),
                   (["--moment","2"],"1\n"),(["--moment","5"],"1\n"),
                   (["--moment","34"],"1\n"),(["--threshold","0"],"1\n"),
                   (["--threshold","-1"],"1\n"),(["--seed-words","0"],"1\n"),
                   (["--seed-words",str(MASK+1)+",0"],"1\n"),
                   ([],"#"+"a"*8193+"\n"),([],"#\n"*32769),
                   ([],"0\n"*16385)]
        for options,text in invalid:
            path.write_text(text)
            result=process([executable,"sr-vector",str(path),"--json",*options],quiet=True)
            require(result.returncode != 0 and not result.stdout and result.stderr,
                    f"invalid vector invocation was accepted: {options}")
        path.write_bytes(b"\xff\n")
        result=process([executable,"sr-vector",str(path),"--json"],quiet=True)
        require(result.returncode != 0 and not result.stdout, "invalid UTF-8 was accepted")
    count=len(cases)+len(invalid)+2
    print(f"{count}/{count} fixed-vector SR exact replay and rejection cases passed",flush=True)
    return count


if __name__ == "__main__":
    run()
