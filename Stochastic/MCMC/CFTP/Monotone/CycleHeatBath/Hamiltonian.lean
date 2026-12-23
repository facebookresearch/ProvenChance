-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Monotone.CycleHeatBath.GibbsLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace Stochastic.CFTP.Monotone.CycleHeatBath.Gibbs
open scoped ENNReal BigOperators

def spin : Bool → ℝ
  | false => -1
  | true => 1

noncomputable def coupling : ℝ := Real.log 2 / 2

theorem coupling_positive : 0 < coupling :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

def interaction {n : Nat} (positive : 0 < n) (state : Configuration n) : ℝ :=
  ∑ site, spin (state site) * spin (state (next positive site))

theorem bond_eq_exp (left right : Bool) :
    (bond left right : ℝ) = Real.exp (coupling * (spin left * spin right + 1)) := by
  have identity : spin left * spin right + 1 = if left = right then 2 else 0 := by
    cases left <;> cases right <;> norm_num [spin]
  rw [identity]
  unfold bond
  split_ifs
  · have exponent : coupling * 2 = Real.log 2 := by unfold coupling; ring
    rw [exponent, Real.exp_log (by norm_num)]
    norm_num
  · simp

/-- The rational bond product is a common positive factor times the classical
zero-field Gibbs weight exp(J * sum_i sigma_i sigma_(i+1)). -/
theorem weight_eq_exp {n : Nat} (positive : 0 < n) (state : Configuration n) :
    (weight positive state : ℝ) = Real.exp (coupling * ((interaction positive state) + n)) := by
  simp only [weight, Rat.cast_prod, bond_eq_exp]
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

theorem weight_eq_gibbs {n : Nat} (positive : 0 < n) (state : Configuration n) :
    (weight positive state : ℝ) = Real.exp (coupling * n) * Real.exp (coupling * interaction positive state) := by
  rw [weight_eq_exp, mul_add, Real.exp_add]
  exact mul_comm _ _

theorem partition_eq_gibbs {n : Nat} (positive : 0 < n) :
    (partition positive : ℝ) = Real.exp (coupling * n) *
      ∑ state : Configuration n, Real.exp (coupling * interaction positive state) := by
  simp only [partition, Rat.cast_sum, weight_eq_gibbs, Finset.mul_sum]

/-- The exact atom formula for the law of the existing packed CFTP output.
The Gibbs normalization includes every configuration of the n-site cycle. -/
theorem mass_gibbs_formula {n : Nat} (positive : 0 < n) (state : Configuration n) :
    (mass positive).pmf (encoding n state) = ENNReal.ofReal
      (Real.exp (coupling * interaction positive state) /
        ∑ other : Configuration n, Real.exp (coupling * interaction positive other)) := by
  rw [Speculative.Mass.pmf_apply, mass_value, Equiv.symm_apply_apply, Rat.cast_div,
    weight_eq_gibbs, partition_eq_gibbs, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

end Stochastic.CFTP.Monotone.CycleHeatBath.Gibbs
