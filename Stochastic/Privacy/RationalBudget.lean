-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Privacy.Execution
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section

namespace Stochastic.Privacy
open scoped ENNReal

/-- An exact rational upper bound, so the CLI never rounds an exponential
down while reporting an additive privacy budget. -/
def deltaBound (epsilon : ℚ) : ℚ := (1 + 3^⌈epsilon⌉₊) / 2^128

theorem exp_le_three_ceil (epsilon : ℚ) : Real.exp (epsilon : ℝ) ≤ (3 : ℝ)^⌈epsilon⌉₊ := by
  have ceiling : (epsilon : ℝ) ≤ (⌈epsilon⌉₊ : ℝ) := by
    exact_mod_cast Nat.le_ceil epsilon
  calc
    _ ≤ Real.exp (⌈epsilon⌉₊ : ℝ) := Real.exp_le_exp.mpr ceiling
    _ = Real.exp 1 ^ ⌈epsilon⌉₊ := by
      simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) ⌈epsilon⌉₊
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _

theorem numerical_slack_le_deltaBound (epsilon : ℚ) :
    (1 + ENNReal.ofReal (Real.exp (epsilon : ℝ))) * ENNReal.ofReal (1 / 2^128) ≤
      ENNReal.ofReal (deltaBound epsilon : ℝ) := by
  have exponential := ENNReal.ofReal_le_ofReal (exp_le_three_ceil epsilon)
  calc
    _ ≤ (1 + ENNReal.ofReal ((3 : ℝ)^⌈epsilon⌉₊)) * ENNReal.ofReal (1 / 2^128) :=
      mul_le_mul_left (add_le_add_right exponential 1) _
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1)
          (by positivity : (0 : ℝ) ≤ 3^⌈epsilon⌉₊),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + 3^⌈epsilon⌉₊)]
      congr 1
      simp only [deltaBound, Rat.cast_div, Rat.cast_add, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
      ring

theorem releaseMean_privacy_rational (parameters : MeanParameters)
    (left right : Fin parameters.size → ℚ) (adjacent : BoundedQuery.Adjacent left right)
    (s : Set Float) :
    ((EntropyVector.seedProgram 4).law.map (releaseMean parameters left)).toMeasure s ≤
      ENNReal.ofReal (Real.exp (parameters.epsilon.value : ℝ)) *
        ((EntropyVector.seedProgram 4).law.map (releaseMean parameters right)).toMeasure s +
      ENNReal.ofReal (deltaBound parameters.epsilon.value : ℝ) :=
  (releaseMean_privacy parameters left right adjacent s).trans
    (add_le_add_right (numerical_slack_le_deltaBound parameters.epsilon.value) _)

end Stochastic.Privacy
