#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Integer/rational IEEE binary64 oracle for independent native replay.

The oracle rounds the exact result using adjacent representable values and
the even significand rule. It performs no host floating-point arithmetic.
"""

from __future__ import annotations

from fractions import Fraction

SIGN = 1 << 63
FRACTION = (1 << 52)-1
INFINITY = 0x7FF0000000000000


def power_two(exponent: int) -> Fraction:
    return Fraction(1 << exponent) if exponent >= 0 else Fraction(1, 1 << -exponent)


def decode(word: int) -> Fraction:
    if not 0 <= word < 1 << 64:
        raise ValueError("invalid binary64 word")
    exponent, significand = (word >> 52) & 2047, word & FRACTION
    if exponent == 2047:
        raise ValueError("nonfinite binary64 value")
    if exponent:
        significand += 1 << 52
        value = significand*power_two(exponent-1075)
    else:
        value = significand*power_two(-1074)
    return -value if word & SIGN else value


def round_bits(value: Fraction, *, negative_zero: bool = False) -> int:
    value = Fraction(value)
    sign = SIGN if value < 0 or value == 0 and negative_zero else 0
    value = abs(value)
    if not value:
        return sign
    exponent = value.numerator.bit_length()-value.denominator.bit_length()
    if value < power_two(exponent):
        exponent -= 1
    if exponent > 1023:
        return sign | INFINITY
    spacing = power_two(max(exponent-52, -1074))
    scaled = value/spacing
    lower, remainder = divmod(scaled.numerator, scaled.denominator)
    upper = 2*remainder > scaled.denominator or (
        2*remainder == scaled.denominator and lower & 1)
    significand = lower+int(upper)
    if exponent < -1022:
        # A rounded subnormal may be the smallest normal: its bit pattern
        # is still exactly the rounded integer significand.
        return sign | significand
    if significand == 1 << 53:
        exponent += 1
        significand >>= 1
    if exponent > 1023:
        return sign | INFINITY
    return sign | ((exponent+1023) << 52) | (significand-(1 << 52))


def add(left: int, right: int) -> int:
    value = decode(left)+decode(right)
    # Under round-to-nearest, exact cancellation has positive zero.
    # Adding two negative zeroes is the one finite zero exception.
    return round_bits(value, negative_zero=left == SIGN and right == SIGN)


def divide(left: int, right: int) -> int:
    denominator = decode(right)
    if not denominator:
        raise ValueError("zero denominator in finite replay")
    return round_bits(decode(left)/denominator,
                      negative_zero=bool((left ^ right) & SIGN))
