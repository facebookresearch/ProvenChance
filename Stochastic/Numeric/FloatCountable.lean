-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEEOracleMeasurable
@[expose] public section
namespace Stochastic.Numeric

/-- Lean's modeled Float equality is determined by its stored bits, including NaN and zero. -/
theorem float_toBits_injective : Function.Injective Float.toBits := by
  intro a b hb
  cases a with
  | ofModel a =>
    cases b with
    | ofModel b =>
      cases a with
      | mk bitsA proofA =>
        cases b with
        | mk bitsB proofB =>
          change bitsA = bitsB at hb
          cases hb
          rfl

instance floatCountable : Countable Float :=
  (SplitMix.finEquiv.injective.comp float_toBits_injective).countable

end Stochastic.Numeric
