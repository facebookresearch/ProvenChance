#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Replay seeded tests and exact CP endpoints using independent binomial sums."""

from __future__ import annotations

from fractions import Fraction
from math import comb
from pathlib import Path
import json
import random
import tempfile

from reference import PRIME, finite_pair, seed_for_word
from schema import validate
from verification import ROOT, process, require


def tail(n: int, s: int, p: Fraction) -> Fraction:
    # Direct binomial expansion, independent of the library's row recurrence.
    return sum((Fraction(comb(n, j))*p**j*(1-p)**(n-j)
                for j in range(min(s, n)+1)), Fraction())


def interval(n: int, s: int, level: Fraction, fuel: int) -> tuple[Fraction, Fraction]:
    if s >= n:
        return Fraction(1), Fraction(1)
    lower, upper = Fraction(), Fraction(1)
    for _ in range(fuel):
        mid = (lower+upper)/2
        if tail(n, s, mid) < level:
            upper = mid
        else:
            lower = mid
    return lower, upper


def matmul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    return [[sum(a[i][k]*b[k][j] for k in range(len(a))) % PRIME
             for j in range(len(a))] for i in range(len(a))]


def matvec(a: list[list[int]], v: list[int]) -> list[int]:
    return [sum(x*y for x, y in zip(row, v)) % PRIME for row in a]


def replay(a: list[list[int]], b: list[list[int]], c: list[list[int]], words: list[int]) -> tuple[int, int, bool]:
    n = len(a)
    require(len(words) % n == 0, "incomplete trial block")
    truth = matmul(a, b) == [[x % PRIME for x in row] for row in c]
    failures, unavailable = 0, 0
    for first in range(0, len(words), n):
        digits = [finite_pair(word) for word in words[first:first+n]]
        if any(pair is None for pair in digits):
            unavailable += 1
            failures += 1
            continue
        vector = [pair[0] for pair in digits if pair is not None]
        answer = matvec(a, matvec(b, vector)) == matvec(c, vector)
        failures += answer != truth
    return failures, unavailable, truth


def cp_tests() -> int:
    cases = 0
    executable = str(ROOT / ".lake/build/bin/provenchance")

    def invoke(args: list[str], code: int = 0, diagnostic: str = "") -> dict | None:
        nonlocal cases
        result = process([executable, *args], timeout=180, quiet=True)
        require(result.returncode == code, f"certify exit {result.returncode}: {result.stderr}")
        if code:
            require(diagnostic in result.stderr and not result.stdout, "missing certify diagnostic")
            output = None
        else:
            require(not result.stderr, "successful certify run wrote errors")
            def unique(pairs):
                obj = dict(pairs)
                require(len(obj) == len(pairs), "duplicate certify output key")
                return obj
            output = json.loads(result.stdout, object_pairs_hook=unique)
            validate(output, "certify-output.schema.json")
        cases += 1
        return output

    with tempfile.TemporaryDirectory(prefix="provenchance-certify-") as directory:
        data = Path(directory)/"matrix.txt"

        def check(a: list[list[int]], b: list[list[int]], c: list[list[int]], words: list[int],
                  level: Fraction = Fraction(1, 20), epsilon: Fraction = Fraction(1, 10),
                  fuel: int = 24) -> dict:
            data.write_text("".join(f"{entry}\n" for matrix in (a, b, c) for row in matrix for entry in row))
            n, trials = len(a), len(words)//len(a)
            output = invoke(["certify", "matrix-check", str(data), "--dimension", str(n),
                             "--trials", str(trials), "--bits", str(fuel), "--delta", str(float(level)),
                             "--epsilon", str(float(epsilon)), "--seed-words", ",".join(map(str, words)), "--json"])
            assert output is not None
            failures, unavailable, truth = replay(a, b, c, words)
            lower, upper = interval(trials, failures, level, fuel)
            require((output["failures"], output["unavailable_trials"], output["validation_product_equal"]) ==
                    (failures, unavailable, truth), "seeded checker count or validation truth differs")
            require(Fraction(output["endpoint_lower_exact"]) == lower
                    and Fraction(output["endpoint_upper_exact"]) == upper
                    and Fraction(output["endpoint_width_exact"]) == upper-lower,
                    "exact CP endpoint differs from independent binomial expansion")
            require(output["outcome"] == ("certified" if upper <= epsilon else "inconclusive"),
                    "certification did not use its conservative endpoint")
            require(output["seed_words"] == list(map(str, words))
                    and output["reference_seed_law"] == "uniform_joint_uint64_vector"
                    and output["physical_source_law_proved"] is False,
                    "certify source metadata differs from its contract")
            if failures < trials:
                require(upper-lower == Fraction(1, 2**fuel)
                        and tail(trials, failures, lower) >= level
                        and tail(trials, failures, upper) < level, "CP root bracket is invalid")
            else:
                require(lower == upper == 1, "all-failures endpoint must be one")
            return output

        rng = random.Random(543221)
        # Independent fresh blocks, proper endpoints, and both truth outcomes.
        for n, trials in ((1, 1), (1, 16), (2, 8), (3, 5)):
            a = [[rng.randrange(-20, 21) for _ in range(n)] for _ in range(n)]
            b = [[rng.randrange(-20, 21) for _ in range(n)] for _ in range(n)]
            c = matmul(a, b)
            words = [rng.randrange(2**64) for _ in range(n*trials)]
            check(a, b, c, words)
            c[0][0] += 1
            check(a, b, c, words)

        # A zero challenge falsely accepts a wrong scalar product; rejection
        # is charged as failure, never discarded or silently renormalized.
        zero = seed_for_word(0)
        rejected = seed_for_word(PRIME)
        for failures in (0, 1, 4, 8, 16):
            words = [zero]*failures+[0]*(16-failures)
            check([[2]], [[3]], [[7]], words, epsilon=Fraction(1, 2), fuel=16)
        check([[2]], [[3]], [[6]], [rejected]+[0]*15)
        check([[2]], [[3]], [[7]], [rejected, 0, zero, 0]*4)
        # Modular aliasing is part of the stated contract.
        check([[PRIME+2]], [[3]], [[6]], [0]*16)
        # Endpoint comparisons include equality and minimal bisection depth.
        check([[2]], [[3]], [[6]], [0]*16, epsilon=Fraction(1, 2), fuel=1)
        check([[2]], [[3]], [[6]], [0]*128, fuel=48)

        data.write_text("2\n3\n6\n")
        output = invoke(["certify", "matrix-check", str(data), "--dimension", "1", "--trials", "8", "--bits", "16", "--json"])
        assert output is not None
        repeated = invoke(["certify", "matrix-check", str(data), "--dimension", "1", "--trials", "8", "--bits", "16",
                           "--seed-words", ",".join(output["seed_words"]), "--json"])
        assert repeated is not None
        require({k:v for k,v in output.items() if k != "seed_source"} ==
                {k:v for k,v in repeated.items() if k != "seed_source"}, "certify OS source failed replay")
        for args, diagnostic in [(["--dimension", "0"], "--dimension must be"),
                                 (["--dimension", "129"], "--dimension must be"),
                                 (["--trials", "0"], "--trials must be"),
                                 (["--trials", "257"], "--trials must be"),
                                 (["--dimension", "128", "--trials", "33"], "exceeds 4096"),
                                 (["--delta", "1"], "strictly between"),
                                 (["--epsilon", "1"], "strictly between"),
                                 (["--bits", "0"], "--bits must be"),
                                 (["--bits", "65"], "--bits must be"),
                                 (["--seed-words", "18446744073709551616"], "each seed word"),
                                 (["--unknown"], "unrecognized")]:
            invoke(["certify", "matrix-check", str(data), "--dimension", "1", *args, "--json"], 2, diagnostic)
        invoke(["certify", "matrix-check", str(data), "--dimension", "1", "--trials", "2", "--seed-words", "0", "--json"],
               1, "exactly 2 seed words")
        data.write_text("0.5\n3\n6\n")
        invoke(["certify", "matrix-check", str(data), "--dimension", "1", "--seed-words", "0", "--json"],
               1, "exact integers")
        data.write_text("2\n3\n")
        invoke(["certify", "matrix-check", str(data), "--dimension", "1", "--seed-words", "0", "--json"],
               1, "3*N*N")
    return cases


if __name__ == "__main__":
    print(f"CLOPPER-PEARSON: {cp_tests()} independently replayed certification cases", flush=True)
