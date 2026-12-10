#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent rational replay of every operation in k-wise SR executions."""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import json
from operator import xor

from reference import MASK
from schema import validate
from sr_tests import BASE, binary64_bits, key, round_sr
from verification import ROOT, process, require


def source_count(blocks: int, order: int) -> int:
    return (blocks*(order+1)+1)//2


def fixture_words(blocks: int, order: int, pattern: int) -> list[int]:
    return [((index+1)*0x9E3779B97F4A7C15 ^ pattern ^ (index << 47)) & MASK
            for index in range(source_count(blocks, order))]


def replay(blocks: int, order: int, words: list[int]) -> tuple[Fraction, list[int]]:
    require(len(words) == source_count(blocks, order), "incorrect replay source length")
    digits = [digit for word in words for digit in key(word)]
    value = Fraction(BASE)
    inputs = [Fraction(1, 2)]*order+[Fraction(BASE), Fraction(-BASE)]
    for block in range(blocks):
        coefficients = digits[block*(order+1):(block+1)*(order+1)]
        require(len(coefficients) == order+1, "incomplete replay block")
        rounding_words = coefficients[:order]+[reduce(xor, coefficients[:order], 0), coefficients[order]]
        for operand, entropy in zip(inputs, rounding_words, strict=True):
            value = round_sr(value+operand, entropy)
    return value, digits


def check_output(output: dict, blocks: int, order: int, words: list[int] | None = None) -> None:
    validate(output, "sr-kwise-output.schema.json")
    actual_words = list(map(int, output["seed_words"]))
    require(all(0 <= word <= MASK for word in actual_words), "source outside UInt64")
    if words is not None:
        require(actual_words == words and output["seed_source"] == "explicit_word_vector",
                "reported source differs from the supplied vector")
    count = source_count(blocks, order)
    require(output["blocks"] == blocks and output["independence_order"] == order
            and output["half_addends_per_block"] == order and output["additions"] == (order+2)*blocks,
            "incorrect SR input or operation count")
    require(output["source_word_count"] == count and output["source_bits"] == 64*count
            and output["generator_coefficient_count"] == blocks*(order+1)
            and output["unused_source_digits"] == 2*count-blocks*(order+1),
            "incorrect source or digit accounting")
    require(output["input_block_exact"] == ["1/2"]*order+[str(BASE), str(-BASE)], "incorrect fixed inputs")
    value, digits = replay(blocks, order, actual_words)
    require(list(map(int, output["source_codec_digits"])) == digits, "complete source codec differs from replay")
    exact = Fraction(BASE)+Fraction(blocks*order, 2)
    require(Fraction(output["exact_result"]) == exact and Fraction(output["result_exact"]) == value
            and Fraction(output["error_exact"]) == value-exact and int(output["result_bits"]) == binary64_bits(value),
            "native stored result differs from independent exact-rational operation replay")
    sign = -1 if order % 2 == 0 else 1
    require(Fraction(output["ensemble_error_mean_exact"]) == Fraction(sign*blocks, 2)
            and Fraction(output["ensemble_mean_squared_error_lower_bound_exact"]) == Fraction(blocks*blocks, 4)
            and output["linear_loss_direction"] == ("negative" if sign < 0 else "positive")
            and Fraction(output["linear_loss_threshold_exact"]) == Fraction(blocks, 4)
            and Fraction(output["linear_loss_probability_lower_bound_exact"]) == Fraction(1, 2*order+3),
            "incorrect ensemble theorem constants")
    variance = Fraction(blocks) if order == 1 else Fraction(blocks*(order+1), 4)
    mse = Fraction(blocks*blocks, 4)+variance
    cantelli = Fraction(blocks*blocks)/(blocks*blocks+16*variance)
    fourth = (Fraction(3*blocks*blocks-2*blocks) if order == 1 else
              Fraction(3*(blocks*(order+1))**2-2*blocks*(order+1), 16) if order >= 4 else None)
    fourth_probability = None if fourth is None else 1-fourth/Fraction(blocks, 4)**4
    require(Fraction(output["ensemble_centered_variance_exact"]) == variance
            and Fraction(output["ensemble_mean_squared_error_exact"]) == mse
            and Fraction(output["linear_loss_probability_cantelli_lower_bound_exact"]) == cantelli,
            "incorrect exact SR variance, MSE, or Cantelli bound")
    for field, expected in [("ensemble_centered_fourth_moment_exact", fourth),
                            ("linear_loss_probability_fourth_lower_bound_exact", fourth_probability)]:
        require(output[field] is None if expected is None else
                output[field] is not None and Fraction(output[field]) == expected,
                f"incorrect availability or value of {field}")
    require(Fraction(output["linear_loss_probability_sharp_lower_bound_exact"]) ==
            max(Fraction(1, 2*order+3), cantelli, fourth_probability or 0),
            "incorrect strongest SR linear-error probability")


def run() -> int:
    executable = str(ROOT/".lake/build/bin/provenchance")
    cases = 0

    def execute(blocks: int, order: int, words: list[int] | None, *, defaults: bool = False) -> None:
        nonlocal cases
        args = [executable, "sr-kwise-counterexample", "--json"]
        if not defaults:
            args += ["--blocks", str(blocks), "--order", str(order)]
        if words is not None:
            args += ["--seed-words", ",".join(map(str, words))]
        result = process(args, quiet=True)
        require(result.returncode == 0, f"valid k-wise SR execution failed: {result.stderr}")
        output = json.loads(result.stdout)
        check_output(output, blocks, order, words)
        if words is None:
            require(output["seed_source"] == "system_entropy", "incorrect system source label")
        cases += 1

    for order in [1, 2, 3, 4, 7, 8, 63, 64]:
        for blocks in [1, 5]:
            execute(blocks, order, fixture_words(blocks, order, order+blocks))
    execute(128, 4, fixture_words(128, 4, MASK), defaults=True)
    execute(4096, 1, fixture_words(4096, 1, 1))
    execute(128, 63, fixture_words(128, 63, 2))
    execute(3, 2, [0]*source_count(3, 2))
    execute(3, 2, [MASK]*source_count(3, 2))
    execute(3, 4, None)

    invalid = [
        ["--blocks", "0"], ["--blocks", "4097"], ["--order", "0"], ["--order", "65"],
        ["--blocks", "4096", "--order", "2"], ["--order", "bad"], ["--order"], ["--unknown"],
        ["--blocks", "1", "--order", "3", "--seed-words", "0"],
        ["--blocks", "1", "--order", "3", "--seed-words", "0,1,2"],
        ["--blocks", "1", "--order", "3", "--seed-words", f"{MASK+1},0"],
        ["--blocks", "1", "--order", "3", "--seed-words", ""],
        ["--blocks", "1", "--order", "3", "--seed-words", "-1,0"],
    ]
    for args in invalid:
        result = process([executable, "sr-kwise-counterexample", *args, "--json"], quiet=True)
        require(result.returncode == 2 and not result.stdout.strip(), "invalid k-wise SR request was executed")
        cases += 1
    help_result = process([executable, "sr-kwise-counterexample", "--help"], quiet=True)
    require(help_result.returncode == 0 and "ceil(B*(K+1)/2)" in help_result.stdout, "missing k-wise SR help")
    cases += 1
    print(f"K-WISE STOCHASTIC ROUNDING: {cases}/{cases} cases passed (independent exact-rational replay)", flush=True)
    return cases


if __name__ == "__main__":
    run()
