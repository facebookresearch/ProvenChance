#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Exact arithmetic replay of the higher-order native anytime estimator."""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import json
import random
import tempfile

from binary64_reference import add, decode, divide, round_bits
from reference import MASK, bits, next_word
from schema import validate
from sketch_tests import FIELD_MASK, multiply
from verification import ROOT, process, require

CARDINAL = 1 << 32


def floor_root(value: int, degree: int) -> int:
    require(value >= 0 and degree > 0, "invalid exact root arguments")
    if value < 2:
        return value
    low, high = 0, 1 << ((value.bit_length()+degree-1)//degree)
    while high-low > 1:
        mid = (low+high)//2
        if mid**degree <= value:
            low = mid
        else:
            high = mid
    return high if high**degree == value else low


def coefficient(m: int) -> int:
    return 2*8**(2*m-1)*2**m*(6*m)**m


@lru_cache(maxsize=4096)
def integer_threshold(m: int, denominator: int, epoch: int) -> int:
    return floor_root(coefficient(m)*2**((epoch+1)*m)*denominator, 2*m)+1


def components(values: list[Fraction], represented: list[int], moment: int,
               horizon: int, delta: Fraction, count: int) -> tuple[Fraction, Fraction, Fraction, int, int]:
    exact_represented = list(map(decode, represented))
    bound = max(map(abs, exact_represented))
    conversion = max(abs(a-b) for a, b in zip(values, exact_represented))
    underflow = Fraction(1, 2**1075)
    statistical_range = bound+conversion+underflow
    epochs = horizon.bit_length()
    denominator = epochs*delta.denominator//delta.numerator+1
    threshold = integer_threshold(moment//2, denominator, count.bit_length()-1)
    return (statistical_range*threshold/count,
            conversion+Fraction(count+1, 2**53)*bound+underflow,
            Fraction(2*len(values), CARDINAL)*statistical_range, epochs, denominator)


def coefficients(words: list[int]) -> list[int]:
    result = []
    for seed in words:
        word, _ = next_word(seed)
        result.extend([word >> 32, word & FIELD_MASK])
    return result


def field_value(coeffs: list[int], point: int) -> int:
    # Direct powers with carryless convolution and polynomial long division.
    # Native evaluation uses Horner and shift/reduce multiplication.
    power, result = 1, 0
    for value in coeffs:
        result ^= multiply(value, power)
        power = multiply(power, point)
    return result


def replay(values: list[Fraction], represented: list[int], words: list[int], moment: int,
           horizon: int, delta: Fraction, epsilon: Fraction, rule: str) -> tuple[int, int, bool]:
    coeffs = coefficients(words)
    total = 0
    constant = all(value == represented[0] for value in represented)
    for count in range(1, horizon+1):
        index = 0 if constant else field_value(coeffs, count-1) % len(values)
        total = add(total, represented[index])
        mean = divide(total, round_bits(Fraction(count)))
        statistical, numerical, bias, _, _ = components(values, represented, moment, horizon, delta, count)
        radius = statistical+numerical+bias
        halted = (rule == "precision" and radius <= epsilon or
                  rule == "sign" and radius < abs(decode(mean)))
        if halted:
            return count, mean, True
    return horizon, mean, False


def check_output(output: dict, values: list[Fraction], represented: list[int], moment: int,
                 horizon: int, delta: Fraction, epsilon: Fraction, rule: str,
                 words: list[int] | None = None) -> None:
    validate(output, "even-output.schema.json")
    actual = list(map(int, output["seed_words"]))
    require(len(actual) == moment//2 and all(0 <= word <= MASK for word in actual),
            "incomplete higher-order source vector")
    if words is not None:
        require(actual == words and output["seed_source"] == "explicit_word_vector", "source words changed")
    count, mean, halted = replay(values, represented, actual, moment, horizon, delta, epsilon, rule)
    statistical, numerical, bias, epochs, denominator = components(values, represented, moment, horizon, delta, count)
    radius = statistical+numerical+bias
    require(output["bound_applies_to_this_run"] is False and output["ensemble_bound_proved"] is True,
            "higher-order ensemble bound was presented as a per-run certificate")
    require(output["vacuous_interval"] is (radius >= max(map(abs,map(decode,represented)))),
            "higher-order interval width flag differs from the reported range and radius")
    require(output["samples_used"] == count and int(output["estimate_bits"]) == mean,
            "native Float operations or stopping time differ from the exact IEEE replay")
    require(output["outcome"] == ("stopped" if halted else "horizon"), "stopping outcome differs")
    require(output["horizon"] == horizon and output["stop_rule"] == rule and output["rows"] == len(values),
            "executed configuration differs from the report")
    require(output["maximal_moment"] == output["independence_order"] == moment
            and output["polynomial_degree"] == moment-1 and output["word_count"] == moment//2
            and output["key_bits"] == 32*moment, "polynomial/key parameters differ")
    require(output["epochs"] == epochs and int(output["epoch_budget_denominator"]) == denominator
            and int(output["statistical_coefficient_exact"]) == coefficient(moment//2),
            "integer confidence plan differs")
    require(Fraction(output["successful_error_probability_bound_exact"]) == Fraction(epochs, denominator)
            < delta, "simultaneous probability bound differs")
    expected = {"estimate_exact": decode(mean), "statistical_radius_exact": statistical,
                "numerical_allowance_exact": numerical, "residue_bias_allowance_exact": bias,
                "radius_exact": radius, "interval_lower_exact": decode(mean)-radius,
                "interval_upper_exact": decode(mean)+radius, "precision_target_exact": epsilon,
                "requested_error_level_exact": delta,
                "known_represented_range_exact": max(map(abs, map(decode, represented))),
                "input_conversion_allowance_exact": max(abs(a-decode(b)) for a,b in zip(values,represented)),
                "seed_rejection_probability_exact": Fraction(0)}
    for field, value in expected.items():
        require(Fraction(output[field]) == value, f"higher-order field differs: {field}")


def even_tests() -> int:
    cases = 0
    executable = str(ROOT/".lake/build/bin/provenchance")

    def invoke(args: list[str], code: int = 0, diagnostic: str = "") -> dict | None:
        nonlocal cases
        result = process([executable,*args], timeout=180, quiet=True)
        require(result.returncode == code, f"higher-order CLI exit differs: {args}: {result.stderr[-500:]}")
        require(diagnostic in result.stderr,
                f"missing higher-order CLI diagnostic {diagnostic!r}: {args}: {result.stderr[-500:]}")
        cases += 1
        return json.loads(result.stdout) if code == 0 and "--json" in args else None

    with tempfile.TemporaryDirectory(prefix="even-native-",dir=ROOT/".lake") as directory:
        data = Path(directory)/"data.txt"
        text = ["0.1","-1.25","2","0.5"]
        data.write_text("\n".join(text)+"\n")
        values = list(map(Fraction,text))
        represented = [bits(float(value)) for value in text]
        rng = random.Random(910344)

        def run(moment: int, horizon: int, delta: Fraction, epsilon: Fraction, rule: str,
                supplied: list[int] | None) -> None:
            word_text = "random" if supplied is None else ",".join(map(str,supplied))
            output = invoke(["anytime-even",str(data),"--moment",str(moment),"--samples",str(horizon),
                             "--delta",str(float(delta)),"--epsilon",str(float(epsilon)),"--stop-rule",rule,
                             "--seed-words",word_text,"--json"])
            require(output is not None,"missing higher-order JSON")
            check_output(output,values,represented,moment,horizon,delta,epsilon,rule,supplied)

        for moment in range(4,33,2):
            run(moment,17,Fraction(1,8),Fraction(1,4),"horizon",
                [rng.randrange(1<<64) for _ in range(moment//2)])
        for moment in (4,6,8,16,32):
            run(moment,17,Fraction(1,16),Fraction(10**9),"precision",[MASK]*(moment//2))
        run(6,1000,Fraction(1,20),Fraction(1,4),"precision",[0,1,2])
        run(8,257,Fraction(1,16),Fraction(1,4),"sign",None)

        for text in (["0","-0","0"],["1e-1000","-1e-1000"],
                     ["9007199254740992","1","-9007199254740992"],["1.5","-2.25"]):
            data.write_text("\n".join(text)+"\n")
            values = list(map(Fraction,text));represented = [bits(float(value)) for value in text]
            run(6,17,Fraction(1,8),Fraction(1,4),"horizon",[0,MASK,101])
        data.write_text("1\n1\n");values=[Fraction(1),Fraction(1)];represented=[round_bits(Fraction(1))]*2
        run(6,65536,Fraction(1,20),Fraction(1,4),"sign",[17,19,23])

        base = ["anytime-even",str(data)]
        for option, value, reason in [
                ("--moment","3","even"),("--moment","5","even"),("--moment","34","4..32"),
                ("--samples","0","1..1000000"),("--samples","1000001","1..1000000"),
                ("--delta","0","positive"),("--delta","1","strictly"),
                ("--epsilon","0","positive"),("--stop-rule","oracle","precision"),
                ("--seed-words","0,1","exactly 3"),("--seed-words",str(1<<64),"each seed word")]:
            invoke(base+[option,value],2,reason)
        invoke(base+["--unknown"],2,"unknown")
        invoke(base+["--moment"],2,"incomplete")
        invoke(["anytime-even"],2,"provenchance")
        invoke(["anytime-even","--help"])
        invoke(["anytime-even",str(Path(directory)/"missing")],1,"no such file")
        for text, reason in [("", "no observations"),("NaN\n","decimal"),("1e309\n","finite Float"),
                             ("1.7976931348623157e308\n","native anytime plan")]:
            data.write_text(text)
            invoke(base,1,reason)
    print(f"EVEN-ORDER NATIVE ANYTIME: {cases}/{cases} exact IEEE/rational replay cases passed",flush=True)
    return cases


if __name__ == "__main__":
    even_tests()
