-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.FiniteStitch

@[expose] public section

namespace Stochastic.FiniteStitch

/-- Allocate a rational error target to finitely many epochs. Integer
division avoids Float conversion and always rounds the budget upward. -/
def confidenceBudget (epochs : Nat) (delta : ℚ) : Nat :=
  epochs*delta.den / delta.num.toNat + 1

theorem confidenceBudget_positive (epochs : Nat) (delta : ℚ) :
    0 < confidenceBudget epochs delta := Nat.succ_pos _

theorem confidenceBudget_bound (epochs : Nat) (delta : ℚ) (hdelta : 0 < delta) :
    (epochs : ℚ)/(confidenceBudget epochs delta : ℚ) < delta := by
  have hn : 0 < delta.num := Rat.num_pos.mpr hdelta
  have hnNat : 0 < delta.num.toNat := by omega
  have hnum : (delta.num.toNat : ℚ) = delta.num := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  have hdelta_eq : delta = (delta.num.toNat : ℚ)/delta.den := by
    rw [hnum, delta.num_div_den]
  have hnat : epochs*delta.den <
      (epochs*delta.den / delta.num.toNat+1)*delta.num.toNat := by
    have hmod := Nat.mod_lt (epochs*delta.den) hnNat
    have he := Nat.mod_add_div (epochs*delta.den) delta.num.toNat
    nlinarith
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (confidenceBudget_positive epochs delta))).mpr
  conv_rhs => lhs; rw [hdelta_eq]
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ (Nat.cast_pos.mpr delta.den_pos)).mpr
  have hq : (epochs : ℚ)*delta.den <
      ((epochs*delta.den / delta.num.toNat+1 : Nat) : ℚ)*delta.num.toNat := by
    exact_mod_cast hnat
  simpa only [confidenceBudget, mul_comm] using hq

end Stochastic.FiniteStitch
