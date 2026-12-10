-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.AprioriMean

@[expose] public section

namespace Stochastic.Numeric

/-- A preflight description of the actual input conversions, with a common
represented range and conversion budget. No sampled sum is computed here. -/
structure InputProfile {m : Nat} (input : Fin m → Input.Number) where
  values : Fin m → Budget.Value
  range : ℚ
  conversion : ℚ
  range_nonneg : 0 ≤ range
  conversion_nonneg : 0 ≤ conversion
  represented_bound : ∀ i, |(values i).represented| ≤ range
  conversion_bound : ∀ i, (values i).radius ≤ conversion
  input_error : ∀ i, |(values i).represented - (input i).rational| ≤ (values i).radius

def InputProfile.checked {m : Nat} (input : Fin m → Input.Number)
    (values : Fin m → Budget.Value) (R conversion : ℚ) : Option (InputProfile input) :=
  if hR : 0 ≤ R then
    if hc : 0 ≤ conversion then
      if h : ∀ i, |(values i).represented| ≤ R ∧ (values i).radius ≤ conversion ∧
          |(values i).represented - (input i).rational| ≤ (values i).radius then
        some ⟨values, R, conversion, hR, hc, fun i => (h i).1,
          fun i => (h i).2.1, fun i => (h i).2.2⟩
      else none
    else none
  else none

theorem InputProfile.related {m : Nat} {input : Fin m → Input.Number}
    (profile : InputProfile input) (i : Fin m) :
    (profile.values i).Related ((input i).rational : ℝ) := by
  unfold Budget.Value.Related
  exact_mod_cast profile.input_error i

theorem InputProfile.exact_bound {m : Nat} {input : Fin m → Input.Number}
    (profile : InputProfile input) (i : Fin m) :
    |(input i).rational| ≤ profile.range + profile.conversion := by
  have ht := abs_sub_le (input i).rational (profile.values i).represented 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ht
  linarith [profile.represented_bound i, profile.conversion_bound i, profile.input_error i]

/-- A count-specific plan whose range and conversion fields are tied to the
preflight profile by construction. -/
structure InputProfile.MeanSetup {m : Nat} {input : Fin m → Input.Number}
    (profile : InputProfile input) (n : Nat) where
  numerical : IEEE.MeanPlan n
  range_eq : numerical.range = profile.range
  conversion_eq : numerical.conversion = profile.conversion

def InputProfile.setup {m : Nat} {input : Fin m → Input.Number}
    (profile : InputProfile input) (n : Nat) : Option (profile.MeanSetup n) :=
  if hn : 0 < n then
    if hd : rationalValue n.toFloat = some (n : ℚ) then
      if hp : 2 * (n : ℚ) * profile.range ≤ IEEE.maxFinite then
        some ⟨⟨hn, profile.range, profile.range_nonneg, profile.conversion,
          profile.conversion_nonneg, hd, hp⟩, rfl, rfl⟩
      else none
    else none
  else none

end Stochastic.Numeric
