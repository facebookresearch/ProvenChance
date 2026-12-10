#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Proof generation for the standard Lean decimal and rational serializers.

Python proposes digits and rational components. Lean checks every component,
the sufficient digit bound, the standard serializer equality, and the actual
value expression. The generated proof uses no native_decide certificate.
"""

from __future__ import annotations

from fractions import Fraction
import json
import re

from finite_witness import rational_literal
from verification import require


def digit_text(value: str) -> str:
    """Record observed characters using literals of at most 64 characters."""
    if len(value) <= 64:
        return json.dumps(value)
    pieces = []
    while len(value) > 64:
        pieces.append(value[-32:])
        value = value[:-32]
    pieces.append(value)
    return "("+" ++ ".join(json.dumps(part) for part in reversed(pieces))+")"


def text_expression(value: str) -> str:
    """Keep long strings symbolic while certifying the standard serializer.

    The expression is constructed from the observed characters, without
    evaluating their numerical meaning. Rational separators follow the
    standard serializer's grouping so no large UTF-8 append is normalized.
    """
    if len(value) <= 64:
        return json.dumps(value)
    match = re.fullmatch(r"(-?)([0-9]+)(?:/([0-9]+))?", value)
    if match:
        sign, numerator, denominator = match.groups()
        number = digit_text(numerator)
        if sign:
            number = '("-" ++ '+number+")"
        if denominator is not None:
            number = "("+number+' ++ "/" ++ '+digit_text(denominator)+")"
        return number
    return digit_text(value)


class FormattingFacts:
    def __init__(self) -> None:
        self.lines: list[str] = []
        self.naturals: dict[int, str] = {}
        self.integers: dict[int, str] = {}
        self.rationals: dict[Fraction, str] = {}

    def natural(self, value: int) -> str:
        require(value >= 0, "decimal certificate requires a nonnegative natural")
        if value in self.naturals:
            return self.naturals[value]
        name = f"decimal_nat_{len(self.naturals)}"
        self.naturals[value] = name
        digits = str(value)
        if len(digits) > 64:
            block = 32
            quotient = value//10**block
            prefix = self.natural(quotient)
            suffix = digits[-block:]
            k = len(digits)-block-1
            self.lines += [f"theorem {name}_quotient : {value}/10^{block} = {quotient} := by decide",
                           f"theorem {name}_suffix : String.ofList (Nat.toDigitsCore 10 {block} {value} []) =",
                           f"    {json.dumps(suffix)} := by with_unfolding_all decide",
                           f"theorem {name} : toString ({value} : Nat) = {text_expression(digits)} := by",
                           f"  change Nat.repr {value} = _",
                           "  rw [Verification.Decimal.repr_split "
                           f"{value} {block} {k} (by decide) (by decide) (by decide) (by decide)]",
                           f"  rw [{name}_quotient]",
                           f"  have hprefix : Nat.repr {quotient} = {text_expression(digits[:-block])} := {prefix}",
                           f"  rw [hprefix,{name}_suffix]"]
            return name
        self.lines += [f"theorem {name} : toString ({value} : Nat) = {json.dumps(digits)} := by",
                       f"  change Nat.repr {value} = _",
                       "  rw [Verification.Decimal.repr_bounded "
                       f"{value} {len(digits)-1} (by decide) (by decide)]",
                       "  with_unfolding_all decide"]
        return name

    def integer(self, value: int) -> str:
        if value in self.integers:
            return self.integers[value]
        name = f"decimal_int_{len(self.integers)}"
        self.integers[value] = name
        nat_name = self.natural(abs(value))
        self.lines += [f"theorem {name} : toString ({value} : Int) = {text_expression(str(value))} := by"]
        if value >= 0:
            self.lines += [f"  change toString ({value} : Nat) = _", f"  exact {nat_name}"]
        else:
            self.lines += [f"  change \"-\"++toString ({-value} : Nat) = _", f"  rw [{nat_name}]"]
            if len(str(value)) <= 64:
                self.lines += ["  with_unfolding_all decide"]
        return name

    def rational(self, raw: str) -> str:
        value = Fraction(raw)
        canonical = str(value.numerator) if value.denominator == 1 else str(value)
        require(raw == canonical, "rational report text is not the standard reduced representation")
        if value in self.rationals:
            return self.rationals[value]
        name = f"decimal_rat_{len(self.rationals)}"
        self.rationals[value] = name
        numerator, denominator = value.numerator, value.denominator
        ntext = self.integer(numerator)
        dtext = self.natural(denominator)
        expression = rational_literal(raw)
        self.lines += [f"theorem {name}_fields : {expression}.num = {numerator} ∧",
                       f"    {expression}.den = {denominator} := by",
                       "  exact ⟨by norm_num1, by norm_num1⟩",
                       f"theorem {name} : toString {expression} = {text_expression(raw)} := by",
                       f"  have h := Verification.Decimal.rational_text {expression} ({numerator} : Int) {denominator}",
                       f"    {name}_fields.1 {name}_fields.2 {text_expression(str(numerator))}",
                       f"    {text_expression(str(denominator))} {ntext} {dtext}"]
        if len(raw) > 64:
            if denominator != 1:
                self.lines += [f"  rw [ite_eq_right (by decide : {denominator} ≠ 1)] at h", "  exact h"]
            else:
                self.lines += ["  rw [ite_eq_left (by decide)] at h", "  exact h"]
        else:
            self.lines += ["  exact h.trans (by with_unfolding_all decide)"]
        return name

    def rational_expression(self, name: str, expression: str, raw: str) -> str:
        literal = rational_literal(raw)
        text_fact = self.rational(raw)
        if expression == literal:
            return text_fact
        self.lines += [f"theorem {name}_value : {expression} = {literal} := by",
                       "  with_unfolding_all decide",
                       f"theorem {name} : toString ({expression}) = {text_expression(raw)} := by",
                       f"  rw [{name}_value]", f"  exact {text_fact}"]
        return name

    def natural_expression(self, name: str, expression: str, raw: str) -> str:
        value = int(raw)
        require(str(value) == raw, "natural report text is not canonical")
        text_fact = self.natural(value)
        self.lines += [f"theorem {name}_value : {expression} = ({value} : Nat) := by",
                       "  with_unfolding_all decide",
                       f"theorem {name} : toString ({expression}) = {text_expression(raw)} := by",
                       f"  rw [{name}_value]", f"  exact {text_fact}"]
        return name
