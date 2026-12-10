#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Replay the single-stream native application with independent arithmetic."""

from __future__ import annotations

from fractions import Fraction
from math import isqrt
from pathlib import Path
import json
import random
import tempfile

from reference import PRIME, bits, finite_pair, seed_for_word
from schema import validate
from verification import ROOT, process, require


def components(values: list[Fraction], order: int, horizon: int, delta: Fraction,
               count: int, moment: int = 2) -> tuple[Fraction, Fraction, Fraction, int, int]:
    represented = [Fraction.from_float(float(value)) for value in values]
    range_bound = max(map(abs, represented))
    conversion = max(abs(a-b) for a, b in zip(values, represented))
    underflow = Fraction(1, 2**1075)
    statistical_range = range_bound + conversion + underflow
    epochs = horizon.bit_length()
    denominator = epochs * delta.denominator // delta.numerator + 1
    epoch = count.bit_length()-1
    factor = (epoch+2)**2 if order == 2 else 66
    if moment == 4:
        threshold = statistical_range * (isqrt(isqrt(8224 * 2**(2*(epoch+1)) * denominator))+1)
    else:
        threshold = statistical_range * (isqrt(factor * 2**(epoch+1) * denominator)+1)
    statistical = threshold/count
    numerical = conversion + Fraction(count+1, 2**53)*range_bound + underflow
    bias = Fraction(2*len(values), PRIME)*statistical_range
    return statistical, numerical, bias, epochs, denominator


def replay(values: list[Fraction], words: list[int], order: int, horizon: int,
           delta: Fraction, epsilon: Fraction, rule: str, moment: int = 2) -> tuple[int, float, bool] | None:
    decoded = [finite_pair(word) for word in words]
    if any(pair is None for pair in decoded):
        return None
    coefficients = [digit for pair in decoded if pair is not None for digit in pair]
    total = 0.0
    for count in range(1, horizon+1):
        counter = count-1
        field_value = sum(coefficient * pow(counter, degree, PRIME)
                          for degree, coefficient in enumerate(coefficients)) % PRIME
        total += float(values[field_value % len(values)])
        estimate = total/count
        statistical, numerical, bias, _, _ = components(values, order, horizon, delta, count, moment)
        radius = statistical+numerical+bias
        halted = (rule == "precision" and radius <= epsilon or
                  rule == "sign" and radius < abs(Fraction.from_float(estimate)))
        if halted:
            return count, estimate, True
    return horizon, estimate, False


def anytime_tests() -> int:
    cases = 0
    executable = str(ROOT / ".lake/build/bin/provenchance")

    def invoke(args: list[str], code: int = 0, diagnostic: str = "") -> dict | None:
        nonlocal cases
        result = process([executable, *args], timeout=120, quiet=True)
        require(result.returncode == code, f"anytime exit {result.returncode}: {result.stderr}")
        if code:
            require(diagnostic in result.stderr and not result.stdout, "missing anytime diagnostic")
            output = None
        else:
            require(not result.stderr, "successful anytime run wrote errors")
            def unique(pairs):
                obj = dict(pairs)
                require(len(obj) == len(pairs), "duplicate anytime output key")
                return obj
            output = json.loads(result.stdout, object_pairs_hook=unique)
            validate(output, "anytime-output.schema.json")
        cases += 1
        return output

    with tempfile.TemporaryDirectory(prefix="provenchance-anytime-") as directory:
        data = Path(directory)/"data.txt"
        values = [Fraction("0.1"), Fraction("-1.25"), Fraction(2), Fraction("0.5")]
        data.write_text("0.1\n-1.25\n2\n0.5\n")
        rng = random.Random(734001)
        for order in (2, 4):
            for horizon, delta, epsilon, rule in [
                    (1, Fraction(1, 20), Fraction(1, 4), "horizon"),
                    (17, Fraction(1, 8), Fraction(1000), "precision"),
                    (1000, Fraction(1, 20), Fraction(1, 4), "precision"),
                    (257, Fraction(1, 16), Fraction(1, 4), "sign")]:
                words = [rng.randrange(2**64) for _ in range(order//2)]
                output = invoke(["anytime", str(data), "--independence", "pairwise" if order == 2 else "four-wise",
                                 "--samples", str(horizon), "--delta", str(float(delta)),
                                 "--epsilon", str(float(epsilon)), "--stop-rule", rule,
                                 "--seed-words", ",".join(map(str, words)), "--json"])
                assert output is not None
                reference = replay(values, words, order, horizon, delta, epsilon, rule)
                assert reference is not None
                count, estimate, halted = reference
                statistical, numerical, bias, epochs, denominator = components(values, order, horizon, delta, count)
                radius = statistical+numerical+bias
                require(output["vacuous_interval"] is
                        (radius >= Fraction(output["known_represented_range_exact"])),
                        "anytime interval width flag differs from the independently computed radius")
                require(output["outcome"] == ("stopped" if halted else "horizon")
                        and output["samples_used"] == count
                        and int(output["estimate_bits"]) == bits(estimate)
                        and Fraction(output["estimate_exact"]) == Fraction.from_float(estimate),
                        "anytime stream or first stopping count differs from independent IEEE replay")
                require(output["epochs"] == epochs and int(output["epoch_budget_denominator"]) == denominator
                        and Fraction(output["successful_error_probability_bound_exact"]) == Fraction(epochs, denominator)
                        and Fraction(epochs, denominator) < delta,
                        "anytime epoch budget does not meet the requested level")
                for field, expected in [("statistical_radius_exact", statistical),
                                        ("numerical_allowance_exact", numerical),
                                        ("residue_bias_allowance_exact", bias), ("radius_exact", radius),
                                        ("interval_lower_exact", Fraction.from_float(estimate)-radius),
                                        ("interval_upper_exact", Fraction.from_float(estimate)+radius)]:
                    require(Fraction(output[field]) == expected, f"incorrect anytime field: {field}")
                require(output["seed_words"] == list(map(str, words))
                        and output["reference_seed_law"] == "uniform_joint_uint64_vector"
                        and output["ensemble_bound_proved"] is True
                        and output["bound_applies_to_this_run"] is False
                        and output["physical_source_law_proved"] is False,
                        "anytime seed-law metadata differs from the theorem")
                require(Fraction(output["seed_rejection_probability_exact"]) ==
                        1-Fraction(PRIME**2, 2**64)**len(words), "incorrect anytime rejection mass")
                require(not any("population_mean" in key or "population_variance" in key for key in output),
                        "anytime execution added a population oracle")
                require(output["maximal_moment"] == 2 and output["algorithm"] == "native_anytime_v1",
                        "default maximal moment changed")

        # The fourth maximal inequality has a different integer threshold
        # and a different first stopping count; replay both independently.
        for horizon, delta, epsilon, rule in [
                (1, Fraction(1, 20), Fraction(1, 4), "horizon"),
                (17, Fraction(1, 8), Fraction(1000), "precision"),
                (256, Fraction(1, 16), Fraction(1, 4), "horizon"),
                (257, Fraction(1, 16), Fraction(1, 4), "horizon"),
                (1000, Fraction(1, 20), Fraction(1, 4), "precision"),
                (2048, Fraction(1, 8), Fraction(1, 4), "sign")]:
            words = [rng.randrange(2**64), rng.randrange(2**64)]
            output = invoke(["anytime", str(data), "--moment", "4", "--samples", str(horizon),
                             "--delta", str(float(delta)), "--epsilon", str(float(epsilon)),
                             "--stop-rule", rule, "--seed-words", ",".join(map(str, words)), "--json"])
            assert output is not None
            expected = replay(values, words, 4, horizon, delta, epsilon, rule, 4)
            assert expected is not None
            count, estimate, halted = expected
            statistical, numerical, bias, epochs, denominator = components(values, 4, horizon, delta, count, 4)
            require(output["maximal_moment"] == 4 and output["independence_order"] == 4
                    and output["algorithm"] == "native_anytime_fourth_v1"
                    and output["samples_used"] == count and int(output["estimate_bits"]) == bits(estimate)
                    and output["outcome"] == ("stopped" if halted else "horizon"),
                    "fourth-moment native execution differs from independent replay")
            radius = statistical+numerical+bias
            for field, expected_value in [("statistical_radius_exact", statistical),
                                           ("numerical_allowance_exact", numerical),
                                           ("residue_bias_allowance_exact", bias), ("radius_exact", radius),
                                           ("interval_lower_exact", Fraction.from_float(estimate)-radius),
                                           ("interval_upper_exact", Fraction.from_float(estimate)+radius)]:
                require(Fraction(output[field]) == expected_value, f"incorrect fourth-moment field: {field}")
            require(output["epochs"] == epochs and int(output["epoch_budget_denominator"]) == denominator
                    and Fraction(output["successful_error_probability_bound_exact"]) == Fraction(epochs, denominator),
                    "fourth-moment confidence budget differs from its theorem")

        # Inclusive field and dyadic epoch boundaries are covered in the Lean
        # statements; native checks exercise counts immediately around powers of two.
        for horizon in (2, 3, 4, 7, 8, 31, 32, 33):
            output = invoke(["anytime", str(data), "--samples", str(horizon), "--stop-rule", "horizon",
                             "--seed-words", "0,1", "--json"])
            assert output is not None
            require(output["samples_used"] == horizon and output["epochs"] == horizon.bit_length(),
                    "dyadic boundary was assigned to the wrong epoch")

        # A constant zero vector stops for precision after the first draw, but
        # never returns a sign conclusion. Constants of either sign stop later.
        for value, rule, horizon, delta in [("0", "precision", 32, Fraction(1, 20)),
                                            ("0", "sign", 32, Fraction(1, 20)),
                                            ("1", "sign", 8192, Fraction(9, 10)),
                                            ("-1", "sign", 8192, Fraction(9, 10))]:
            data.write_text(value+"\n")
            output = invoke(["anytime", str(data), "--independence", "pairwise", "--samples", str(horizon),
                             "--delta", str(float(delta)), "--stop-rule", rule,
                             "--seed-words", "0", "--json"])
            assert output is not None
            reference = replay([Fraction(value)], [0], 2, horizon, delta, Fraction(1, 4), rule)
            assert reference is not None
            require(output["samples_used"] == reference[0]
                    and output["outcome"] == ("stopped" if reference[2] else "horizon"),
                    "constant-vector precision/sign stopping differs from the verified rule")
            if value != "0":
                require(1 < output["samples_used"] < horizon, "sign fixture did not exercise a delayed exit")

        data.write_text("0.1\n-1.25\n2\n0.5\n")
        output = invoke(["anytime", str(data), "--samples", "8", "--stop-rule", "horizon", "--json"])
        assert output is not None
        replayed = invoke(["anytime", str(data), "--samples", "8", "--stop-rule", "horizon",
                           "--seed-words", ",".join(output["seed_words"]), "--json"])
        assert replayed is not None
        require({k:v for k,v in output.items() if k != "seed_source"} ==
                {k:v for k,v in replayed.items() if k != "seed_source"}, "anytime OS words failed replay")
        for order, words in [("pairwise", [seed_for_word(PRIME << 32)]),
                              ("four-wise", [0, seed_for_word(PRIME)])]:
            output = invoke(["anytime", str(data), "--independence", order, "--samples", "4",
                             "--seed-words", ",".join(map(str, words)), "--json"])
            assert output is not None
            require(output["outcome"] == "seed_rejected" and "estimate_exact" not in output,
                    "anytime source rejection returned an estimate")
        output = invoke(["anytime", str(data), "--moment", "4", "--samples", "8",
                         "--stop-rule", "horizon", "--json"])
        assert output is not None
        replayed = invoke(["anytime", str(data), "--moment", "4", "--samples", "8",
                           "--stop-rule", "horizon", "--seed-words", ",".join(output["seed_words"]), "--json"])
        assert replayed is not None
        require({k:v for k,v in output.items() if k != "seed_source"} ==
                {k:v for k,v in replayed.items() if k != "seed_source"}, "fourth-moment OS words failed replay")
        rejected = invoke(["anytime", str(data), "--moment", "4", "--samples", "4",
                           "--seed-words", f"0,{seed_for_word(PRIME)}", "--json"])
        assert rejected is not None
        require(rejected["outcome"] == "seed_rejected" and rejected["maximal_moment"] == 4,
                "fourth-moment seed rejection returned an unsupported estimate")
        for options, diagnostic in [(["--samples", "0"], "--samples must be"),
                                    (["--samples", "1000001"], "--samples must be"),
                                    (["--delta", "0"], "--delta must be positive"),
                                    (["--delta", "1"], "strictly between"),
                                    (["--delta", "1.1"], "strictly between"),
                                    (["--epsilon", "0"], "--epsilon must be positive"),
                                    (["--independence", "iid"], "--independence must be"),
                                    (["--moment", "3"], "--moment must be"),
                                    (["--moment", "4", "--independence", "pairwise"], "--moment 4 requires"),
                                    (["--independence", "pairwise", "--moment", "4"], "--moment 4 requires"),
                                    (["--stop-rule", "oracle"], "--stop-rule must be"),
                                    (["--unknown"], "unrecognized"),
                                    (["--seed-words", "18446744073709551616"], "each seed word")]:
            invoke(["anytime", str(data), *options, "--json"], 2, diagnostic)
        for order, words, expected in [("pairwise", "0,1", 1), ("four-wise", "0", 2)]:
            invoke(["anytime", str(data), "--independence", order, "--seed-words", words, "--json"],
                   1, f"exactly {expected} seed words")
        # The wrong seed-vector length must not mask a numerical preflight
        # failure, even for a fixture whose first observation could stop early.
        for text, diagnostic in [("1e1000\n", "finite Float representation"),
                                  ("1e308\n", "finite native anytime plan")]:
            data.write_text(text)
            invoke(["anytime", str(data), "--seed-words", "0", "--json"], 1, diagnostic)
    return cases


if __name__ == "__main__":
    print(f"ANYTIME: {anytime_tests()} independently replayed application cases", flush=True)
