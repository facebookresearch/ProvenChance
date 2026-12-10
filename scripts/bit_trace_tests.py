#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Replay actual IO bit samplers using independent exact arithmetic and CDF cells."""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import struct
import tempfile

from reference import MASK, bits
from schema import validate
from verification import ROOT, process, require

SIGNIFICANDS = 1 << 52
ONE_CODE = 1023 * SIGNIFICANDS


def bit_at(words: list[int], index: int) -> int:
    require(index < 64*len(words), "reference exhausted the supplied word vector")
    return words[index//64] >> (index % 64) & 1


def bernoulli(probability_bits: int, words: list[int]) -> tuple[dict, int]:
    probability = struct.unpack("<d", struct.pack("<Q", probability_bits))[0]
    require(math.isfinite(probability) and 0 <= probability <= 1, "invalid Bernoulli reference parameter")
    threshold = Fraction.from_float(probability)
    # Locate the dyadic interval of the uniform. Stop once the whole interval
    # lies on one side of the exact stored probability, including endpoint ties.
    prefix, denominator = 0, 1
    for count in range(1075):
        if Fraction(prefix+1, denominator) <= threshold:
            return {"boolean": True}, count
        if Fraction(prefix, denominator) >= threshold:
            return {"boolean": False}, count
        require(count < 1074, "a dyadic Float parameter did not resolve within 1074 bits")
        prefix = 2*prefix+bit_at(words, count)
        denominator *= 2
    raise RuntimeError("unreachable Bernoulli reference state")


def prefix_uniform(words: list[int]) -> tuple[dict, int]:
    count, exponent = 0, 0
    for leading in range(1022):
        bit = bit_at(words, count)
        count += 1
        if bit:
            exponent = 1022-leading
            break
    mantissa = 0
    for _ in range(52):
        mantissa = 2*mantissa+bit_at(words, count)
        count += 1
    return {"float_bits": str(exponent*SIGNIFICANDS+mantissa)}, count


def ticks(code: int) -> int:
    exponent, fraction = divmod(code, SIGNIFICANDS)
    return fraction if exponent == 0 else (SIGNIFICANDS+fraction) << (exponent-1)


def fixed_uniform(algorithm: str, words: list[int]) -> tuple[dict, int]:
    count = 1074 if algorithm == "ieee-down" else 1075
    ticket = sum(word << (64*i) for i, word in enumerate(words)) & ((1 << count)-1)

    def cut(code: int) -> int:
        if algorithm == "ieee-down":
            return ticks(code)
        if code == 0:
            return 0
        if code <= ONE_CODE:
            return ticks(code-1)+ticks(code)
        return 1 << 1075

    lower, upper = 0, ONE_CODE if algorithm == "ieee-down" else ONE_CODE+1
    while lower+1 < upper:
        middle = (lower+upper)//2
        if cut(middle) <= ticket:
            lower = middle
        else:
            upper = middle
    require(cut(lower) <= ticket < cut(lower+1), "reference CDF cell is invalid")
    return {"float_bits": str(lower)}, count


def reference(algorithm: str, parameter: str, words: list[int]) -> tuple[dict, int]:
    if algorithm == "bernoulli":
        return bernoulli(int(parameter), words)
    require(parameter == "unit", "invalid IEEE uniform reference parameter")
    if algorithm == "ieee-prefix":
        return prefix_uniform(words)
    require(algorithm in {"ieee-down", "ieee-nearest"}, "unknown reference sampler")
    return fixed_uniform(algorithm, words)


def check_trace(report: dict, algorithm: str, parameter: str, words: list[int]) -> None:
    validate(report, "bit-trace.schema.json")
    require(report["algorithm"] == algorithm and report["parameter"] == parameter
            and report["source_words"] == list(map(str, words)), "native trace changed its inputs")
    require(all(0 <= word <= MASK for word in words), "invalid reference source word")
    output, count = reference(algorithm, parameter, words)
    requests = (count+63)//64
    offset = 64 if count == 0 else (count-1) % 64+1
    word = 0 if requests == 0 else words[requests-1]
    require(report["output"] == output and report["query_count"] == count
            and report["consumed_words"] == requests
            and report["buffer"] == {"word_bits": str(word), "offset": offset, "requests": requests},
            "native bit value, stopping cost, retained offset or requests disagree with independent replay")


def run_trace(algorithm: str, parameter: str, words: list[int], path: Path) -> dict:
    result = process([str(ROOT / ".lake/build/bin/stochastic_export"), "--trace-bit", algorithm,
                      parameter, ",".join(map(str, words)), str(path)], timeout=60)
    require(result.returncode == 0, f"native bit trace failed: {result.stdout}{result.stderr}")
    report = json.loads(path.read_text())
    check_trace(report, algorithm, parameter, words)
    return report


def bit_trace_tests() -> int:
    zero, ones = [0]*17, [MASK]*17
    first, last_leading, first_subnormal = [1]+[0]*16, [0]*17, [0]*17
    last_leading[15] = 1 << 61
    first_subnormal[15] = 1 << 62
    mixed = [(0x9E3779B97F4A7C15*(i+1)) & MASK for i in range(17)]
    cases = []
    for probability_bits in [bits(0.0), bits(-0.0), bits(1.0), bits(0.25), bits(0.5),
                             bits(0.75), 1, SIGNIFICANDS, ONE_CODE-1]:
        cases.extend([("bernoulli", str(probability_bits), zero),
                      ("bernoulli", str(probability_bits), ones)])
    cases += [("bernoulli", str(1), first), ("bernoulli", str(bits(0.3)), mixed)]
    cases += [("ieee-prefix", "unit", source)
              for source in [zero, ones, first, last_leading, first_subnormal, mixed]]
    cases += [(algorithm, "unit", source)
              for algorithm in ["ieee-down", "ieee-nearest"] for source in [zero, ones, first, mixed]]
    count = 0
    with tempfile.TemporaryDirectory(prefix="bit-traces-", dir=ROOT / ".lake") as directory:
        root = Path(directory)
        for i, (algorithm, parameter, source) in enumerate(cases):
            run_trace(algorithm, parameter, source, root / f"valid-{i}.json")
            count += 1
        invalid = [("bernoulli", str(bits(value)), zero)
                   for value in [float("nan"), float("inf"), float("-inf"), -0.5, 1.5]]
        invalid += [("ieee-prefix", "unit", [0]*16), ("ieee-nearest", "unit", [0]*16),
                    ("ieee-down", "bad", zero), ("unknown", "unit", zero)]
        for i, (algorithm, parameter, source) in enumerate(invalid):
            path = root / f"invalid-{i}.json"
            result = process([str(ROOT / ".lake/build/bin/stochastic_export"), "--trace-bit", algorithm,
                              parameter, ",".join(map(str, source)), str(path)], timeout=60)
            require(result.returncode != 0 and not path.exists(), "invalid bit request produced a success trace")
            count += 1
    require(count == 43, "bit trace replay coverage changed unexpectedly")
    print(f"Native bit traces: {count}/{count} cases passed", flush=True)
    return count


if __name__ == "__main__":
    bit_trace_tests()
