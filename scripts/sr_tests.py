#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact-rational replay of native binary64 stochastic rounding."""

from __future__ import annotations

from fractions import Fraction
import json

from reference import MASK, next_word
from schema import validate
from sketch_tests import FIELD_MASK, multiply
from verification import ROOT, process, require

BASE = 1 << 52
MAX_BLOCKS = 16384


def power_two(exponent: int) -> Fraction:
    return Fraction(1 << exponent) if exponent >= 0 else Fraction(1, 1 << -exponent)


def exponent_two(value: Fraction) -> int:
    require(value > 0, "SR replay only receives positive intermediate values")
    result = value.numerator.bit_length()-value.denominator.bit_length()
    if value < power_two(result):
        result -= 1
    require(power_two(result) <= value < power_two(result+1), "invalid binary exponent")
    return result


def round_sr(value: Fraction, entropy: int) -> Fraction:
    # Find the two adjacent normal binary64 values from their exact spacing.
    # This does not use the library's fixed-block recurrence or Float arithmetic.
    spacing = power_two(exponent_two(value)-52)
    scaled = value/spacing
    lower, remainder = divmod(scaled.numerator, scaled.denominator)
    upper = entropy % scaled.denominator < remainder
    return (lower+int(upper))*spacing


def binary64_bits(value: Fraction) -> int:
    exponent = exponent_two(value)
    significand = value/power_two(exponent-52)
    require(significand.denominator == 1, "oracle output is not exactly representable")
    mantissa = significand.numerator-BASE
    require(0 <= mantissa < BASE and 1 <= exponent+1023 < 2047, "invalid normal binary64 result")
    return ((exponent+1023) << 52) | mantissa


def key(seed: int) -> list[int]:
    word, _ = next_word(seed)
    return [word >> 32, word & FIELD_MASK]


def entropy_word(coefficients: list[int], point: int) -> int:
    scale = 3 if point % 4 == 0 else 2 if point % 4 == 1 else 1
    return multiply(scale, coefficients[0] ^ multiply(coefficients[1], point))


def replay(blocks: int, seed: int) -> tuple[Fraction, list[int]]:
    coefficients = key(seed)
    value = Fraction(BASE)
    inputs = [Fraction(1, 2), Fraction(1, 2), Fraction(BASE), Fraction(-BASE)]
    for block in range(blocks):
        words = [entropy_word(coefficients, 4*block+j) for j in range(4)]
        require(words[2] == words[0] ^ words[1], "scaled counter violated its full-word relation")
        for operand, word in zip(inputs, words, strict=True):
            value = round_sr(value+operand, word)
    return value, coefficients


def check_output(output: dict, blocks: int, seed: int | None = None) -> None:
    validate(output, "sr-output.schema.json")
    actual_seed = int(output["seed_words"][0])
    require(0 <= actual_seed <= MASK, "source word outside UInt64")
    if seed is not None:
        require(actual_seed == seed and output["seed_source"] == "explicit_word_vector",
                "source word differs from the declared explicit input")
    require(output["blocks"] == blocks and output["additions"] == 4*blocks,
            "SR block or addition count differs from the request")
    value, coefficients = replay(blocks, actual_seed)
    require(list(map(int, output["generator_coefficients"])) == coefficients,
            "SR field coefficients differ from the complete word codec")
    exact = Fraction(BASE+blocks)
    require(Fraction(output["exact_result"]) == exact and Fraction(output["result_exact"]) == value,
            "SR exact value or stored-model value differs from rational replay")
    require(int(output["result_bits"]) == binary64_bits(value), "SR binary64 bits differ from replay")
    require(Fraction(output["error_exact"]) == value-exact, "SR error differs from the executed result")
    require(Fraction(output["ensemble_error_mean_exact"]) == Fraction(-blocks, 2), "incorrect mean error")
    require(Fraction(output["ensemble_mean_squared_error_lower_bound_exact"]) == Fraction(blocks**2, 4),
            "incorrect quadratic mean squared error lower bound")
    require(Fraction(output["ensemble_mean_squared_error_exact"]) == Fraction(blocks**2+3*blocks, 4)
            and Fraction(output["ensemble_centered_variance_exact"]) == Fraction(3*blocks, 4),
            "incorrect exact mean squared error or centered variance")
    require(Fraction(output["linear_loss_probability_cantelli_lower_bound_exact"]) == Fraction(blocks, blocks+12)
            and Fraction(output["linear_loss_probability_sharp_lower_bound_exact"])
            == max(Fraction(1, 3), Fraction(blocks, blocks+12)), "incorrect sharpened linear-loss probability")
    require(Fraction(output["linear_loss_threshold_exact"]) == Fraction(-blocks, 4), "incorrect linear-loss threshold")


def run(executable=None) -> int:
    executable = executable or ROOT / ".lake/build/bin/provenchance"
    cases = 0
    seeds = [0, 1, 2, MASK, 0x0123456789ABCDEF, 0xE220A8397B1DCDAF]
    examples = [(blocks, seed) for blocks in (1, 3, 8) for seed in seeds]
    examples += [(128, 0), (128, 1), (MAX_BLOCKS, 2)]
    for blocks, seed in examples:
        result = process([str(executable), "sr-counterexample", "--blocks", str(blocks),
                          "--seed-words", str(seed), "--json"], quiet=True)
        require(result.returncode == 0, f"native SR execution failed: {result.stderr}")
        check_output(json.loads(result.stdout), blocks, seed)
        cases += 1
    result = process([str(executable), "sr-counterexample", "--blocks", "3", "--json"], quiet=True)
    require(result.returncode == 0, f"system-entropy SR execution failed: {result.stderr}")
    output = json.loads(result.stdout)
    require(output["seed_source"] == "system_entropy", "system source was not disclosed")
    check_output(output, 3)
    cases += 1
    invalid = [
        ["--blocks", "0"], ["--blocks", str(MAX_BLOCKS+1)], ["--blocks", "-1"],
        ["--blocks", "1.5"], ["--blocks"], ["--seed-words", ""],
        ["--seed-words", "0,1"], ["--seed-words", str(1 << 64)],
        ["--seed-words", "-1"], ["--seed-words"], ["--unknown"]
    ]
    for arguments in invalid:
        result = process([str(executable), "sr-counterexample", *arguments], quiet=True)
        require(result.returncode == 2 and not result.stdout, "SR invalid input was not rejected before execution")
        cases += 1
    result = process([str(executable), "sr-counterexample", "--help"], quiet=True)
    require(result.returncode == 0 and "pairwise" in result.stdout and "1..16384" in result.stdout,
            "SR help omitted its source or resource contract")
    cases += 1
    print(f"SR INTEGRATION: {cases} cases passed (independent rational rounding and GF(2^32) replay)", flush=True)
    return cases


if __name__ == "__main__":
    run()
