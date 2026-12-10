#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent integer/Fraction interpretation of the two published protocols."""

from __future__ import annotations

from fractions import Fraction
import math
import struct
import sys

# Bounded CLI input can legitimately produce more than Python's default 4300
# decimal digits in exact moment/certificate fields. Keep a finite limit that
# covers the project's 4096-byte line and 1000-exponent/scale input contracts.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(20000)

MASK = (1 << 64) - 1
DIGIT_SIZE = 1 << 32
PRIME = DIGIT_SIZE - 5
GAMMA = 0x9E3779B97F4A7C15
MULTIPLIER1 = 0xBF58476D1CE4E5B9
MULTIPLIER2 = 0x94D049BB133111EB


def next_word(state: int) -> tuple[int, int]:
    state = (state + GAMMA) & MASK
    word = ((state ^ (state >> 30)) * MULTIPLIER1) & MASK
    word = ((word ^ (word >> 27)) * MULTIPLIER2) & MASK
    return word ^ (word >> 31), state


def seed_for_word(word: int) -> int:
    def undo_shift(value: int, shift: int) -> int:
        result = value
        for _ in range((64 + shift - 1) // shift):
            result = value ^ (result >> shift)
        return result

    value = undo_shift(word, 31)
    value = value * pow(MULTIPLIER2, -1, 1 << 64) & MASK
    value = undo_shift(value, 27)
    value = value * pow(MULTIPLIER1, -1, 1 << 64) & MASK
    return (undo_shift(value, 30) - GAMMA) & MASK


def finite_pair(seed: int) -> tuple[int, int] | None:
    word, _ = next_word(seed)
    pair = word // DIGIT_SIZE, word % DIGIT_SIZE
    return pair if max(pair) < PRIME else None


def indices(protocol: str, seed: int, rows: int, samples: int) -> list[int] | None:
    if protocol == "finite-seed":
        pair = finite_pair(seed)
        if pair is None:
            return None
        a, b = pair
        return [((a * k + b) % PRIME) % rows for k in range(samples)]
    if protocol != "splitmix":
        raise ValueError("unknown word protocol")
    state = seed
    result = []
    threshold = ((1 << 64) // rows) * rows
    for _ in range(samples):
        for _attempt in range(128):
            word, state = next_word(state)
            if word < threshold:
                result.append(word % rows)
                break
        else:
            return None
    return result


def population(values: list[Fraction]) -> tuple[Fraction, Fraction]:
    center = sum(values) / len(values)
    return center, sum((value - center) ** 2 for value in values) / len(values)


def residue_statistics(values: list[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    quotient, remainder = divmod(PRIME, len(values))
    weights = [quotient + (i < remainder) for i in range(len(values))]
    center = sum(weight * value for weight, value in zip(weights, values)) / PRIME
    variance = sum(weight * (value - center) ** 2 for weight, value in zip(weights, values)) / PRIME
    return center, variance, abs(center - population(values)[0])


def bits(value: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def as_float(value: Fraction) -> float:
    try:
        return float(value)
    except OverflowError:
        return -math.inf if value < 0 else math.inf


def simulate(values: list[Fraction], *, samples: int, seed: int, algorithm: str,
             backend: str, protocol: str = "finite-seed", initial: Fraction = Fraction(0),
             tolerance: Fraction | None = None) -> dict:
    center, _ = population(values)
    tape = indices(protocol, seed, len(values), samples)
    if tape is None:
        return {"reference": center, "represented": center, "radius": Fraction(0), "bits": None,
                "steps": 0, "halted": tolerance is not None, "fallback": True, "numerical_fallback": False}
    rational = initial if algorithm == "sgd" else Fraction(0)
    floating = as_float(initial) if algorithm == "sgd" else 0.0
    steps = 0
    for index in tape:
        if tolerance is not None and steps > 0 and abs(rational - center) < tolerance:
            break
        datum = values[index]
        if algorithm == "mean":
            rational += datum
            floating += as_float(datum)
        elif algorithm == "sgd":
            rational -= (rational - datum) / (steps + 1)
            floating -= (floating - as_float(datum)) / (steps + 1)
        else:
            raise ValueError("unknown algorithm")
        steps += 1
    if algorithm == "mean":
        rational /= samples
        floating /= samples
    halted = tolerance is not None and steps > 0 and abs(rational - center) < tolerance
    exact = backend == "rational" or not math.isfinite(floating)
    represented = rational if exact else Fraction.from_float(floating)
    return {"reference": rational, "represented": represented, "radius": abs(represented - rational),
            "bits": None if exact else bits(floating), "steps": steps, "halted": halted,
            "fallback": False, "numerical_fallback": backend != "rational" and exact}
