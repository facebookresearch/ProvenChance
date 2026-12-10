#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent polynomial-convolution replay of the executed AMS sketch."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import json
import random
import tempfile

from reference import MASK, next_word
from schema import validate
from verification import ROOT, process, require

FIELD_MASK = (1 << 32)-1
FIELD_POLYNOMIAL = (1 << 32) | (1 << 22) | (1 << 2) | (1 << 1) | 1


def multiply(a: int, b: int) -> int:
    # Full carryless convolution followed by polynomial long division;
    # the native implementation instead shifts and reduces one bit at a time.
    product = 0
    for j in range(32):
        if b >> j & 1:
            product ^= a << j
    while product.bit_length() > 32:
        product ^= FIELD_POLYNOMIAL << (product.bit_length()-33)
    return product


def coefficients(words: list[int]) -> list[int]:
    require(len(words) == 2, "each AMS row needs two complete words")
    result = []
    for seed in words:
        word, _ = next_word(seed)
        result.extend([word >> 32, word & FIELD_MASK])
    return result


def row(words: list[int], data: list[int]) -> int:
    coeffs = coefficients(words)
    total = 0
    for key in data:
        # Direct polynomial evaluation; independent of native Horner order.
        power, value = 1, 0
        for coefficient in coeffs:
            value ^= multiply(coefficient, power)
            power = multiply(power, key)
        total += 1 if value & 1 else -1
    return total


def check_output(output: dict, data: list[int], epsilon: Fraction,
                 words: list[int] | None = None) -> None:
    validate(output, "sketch-output.schema.json")
    actual_words = list(map(int, output["seed_words"]))
    rows = output["rows"]
    require(len(actual_words) == 2*rows and all(0 <= word <= MASK for word in actual_words),
            "incomplete or invalid joint word vector")
    if words is not None:
        require(actual_words == words and output["seed_source"] == "explicit_word_vector",
                "reported word vector differs from the execution source")
    expected = [row(actual_words[2*i:2*i+2], data) for i in range(rows)]
    require(output["accumulators"] == list(map(str, expected)),
            "AMS accumulators differ from independent polynomial convolution")
    estimate = Fraction(sum(value*value for value in expected), rows)
    require(output["observations"] == len(data)
            and Fraction(output["estimate_exact"]) == estimate,
            "sketch average or observation count differs")
    require(Fraction(output["relative_error_exact"]) == epsilon
            and Fraction(output["interval_lower_exact"]) == estimate/(1+epsilon)
            and Fraction(output["interval_upper_exact"]) == estimate/(1-epsilon)
            and Fraction(output["noncoverage_probability_bound_exact"]) ==
                min(Fraction(1), Fraction(2, rows)/epsilon**2),
            "exact relative-error interval or probability bound differs")
    require(output["ensemble_bound_proved"] is True
            and output["physical_source_law_proved"] is False
            and output["seed_rejection_probability_exact"] == "0",
            "source-law or rejection boundary is misstated")


def sketch_tests() -> int:
    require(multiply(1 << 31, 2) == 0x00400007,
            "reference polynomial omits a binary-field reduction tap")
    cases = 0
    executable = str(ROOT / ".lake/build/bin/provenchance")
    rng = random.Random(0x414D53)

    def invoke(args: list[str], code: int = 0, diagnostic: str = "") -> dict | None:
        nonlocal cases
        result = process([executable, *args], timeout=180, quiet=True)
        require(result.returncode == code, f"sketch exit {result.returncode}: {result.stderr}")
        cases += 1
        if code:
            require(not result.stdout and diagnostic in result.stderr, "missing sketch diagnostic")
            return None
        require(not result.stderr, "successful sketch wrote errors")
        def unique(pairs):
            obj = dict(pairs)
            require(len(obj) == len(pairs), "duplicate sketch output key")
            return obj
        return json.loads(result.stdout, object_pairs_hook=unique)

    with tempfile.TemporaryDirectory(prefix="provenchance-sketch-") as directory:
        path = Path(directory)/"keys.txt"

        def check(data: list[int], words: list[int], epsilon: Fraction = Fraction(1, 2)) -> dict:
            path.write_text("".join(f"{key}\n" for key in data))
            require(len(words) % 2 == 0, "test supplied an incomplete key")
            output = invoke(["sketch-f2", str(path), "--rows", str(len(words)//2),
                             "--epsilon", str(float(epsilon)), "--seed-words",
                             ",".join(map(str, words)), "--json"])
            assert output is not None
            check_output(output, data, epsilon, words)
            return output

        boundary = [5697289922173604375, 6204490082765445028]
        data = [0, 1, 2, 3, 1, 1, FIELD_MASK, FIELD_MASK, 12345]
        output = check(data, boundary+[0, 0, 42, 7])
        require(output["accumulators"] == ["-5", "3", "-7"]
                and Fraction(output["estimate_exact"]) == Fraction(83, 3),
                "independently calculated boundary fixture changed")
        reversed_output = check(list(reversed(data)), boundary+[0, 0, 42, 7])
        require(output["accumulators"] == reversed_output["accumulators"],
                "integer sketch depends on stream permutation")
        path.write_text("# (c) Meta Platforms, Inc. and affiliates.\n\n"+
                        "".join(f"{key}\n" for key in data))
        headed_output = invoke(["sketch-f2", str(path), "--rows", "3", "--epsilon", "0.5",
                                "--seed-words", ",".join(map(str, boundary+[0, 0, 42, 7])), "--json"])
        assert headed_output is not None
        check_output(headed_output, data, Fraction(1, 2), boundary+[0, 0, 42, 7])
        require(headed_output["accumulators"] == output["accumulators"],
                "copyright comment changed the integer stream sketch")
        for key in [0, 1, 2, 1 << 31, FIELD_MASK]:
            repeated = check([key]*129, boundary+[0, 0, MASK, MASK])
            require(Fraction(repeated["estimate_exact"]) == 129**2,
                    "repeated items did not reuse their key's sign")
        check(list(range(32)), [rng.getrandbits(64) for _ in range(16)], Fraction(1, 4))
        check([0, FIELD_MASK], [0, MASK])
        check([17], [rng.getrandbits(64) for _ in range(4096)])
        for _ in range(8):
            keys = [rng.getrandbits(32) for _ in range(15)]
            check(keys+keys[:7], [rng.getrandbits(64) for _ in range(8)])

        path.write_text("0\n1\n0\n4294967295\n")
        output = invoke(["sketch-f2", str(path), "--rows", "3", "--epsilon", "0.25", "--json"])
        assert output is not None
        require(output["seed_source"] == "system_entropy", "system source was not identified")
        check_output(output, [0, 1, 0, FIELD_MASK], Fraction(1, 4))
        output = invoke(["sketch-f2", str(path), "--json"])
        assert output is not None
        require(output["rows"] == 128, "default sketch row count changed")
        check_output(output, [0, 1, 0, FIELD_MASK], Fraction(1, 2))

        base = ["sketch-f2", str(path), "--json"]
        for rows in ["0", "2049", "-1", "1.5"]:
            invoke(base+["--rows", rows], 2)
        for epsilon in ["0", "1", "2", "-0.1", "NaN"]:
            invoke(base+["--epsilon", epsilon], 2)
        invoke(base+["--samples", "1"], 2, "unrecognized")
        invoke(base+["--rows"], 2, "incomplete")
        invoke(base+["--rows", "1", "--seed-words", "0"], 1, "exactly 2 seed words")
        invoke(base+["--seed-words", "18446744073709551616"], 2, "each seed word")
        for text in ["-1\n", "0.5\n", "4294967296\n", "1e309\n"]:
            path.write_text(text)
            invoke(base+["--rows", "1", "--seed-words", "0,0"], 1, "stream keys must")
        for text in ["", "# only a comment\n", "NaN\n"]:
            path.write_text(text)
            invoke(base, 1)
        path.write_text("0\n"*489)
        invoke(base+["--rows", "2048", "--seed-words", "0"], 1, "1000000 updates")

    print(f"SKETCH REPLAY: {cases} independent polynomial and exact-interval cases passed", flush=True)
    return cases


if __name__ == "__main__":
    sketch_tests()
