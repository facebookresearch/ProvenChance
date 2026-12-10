-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Enclosure
public import Stochastic.Watermark.Gamma.Sum
@[expose] public section

namespace Stochastic.WatermarkScore
open MeasureTheory ProbabilityTheory

abbrev Word := Fin (2^32)
def uniform (word : Word) : ℚ := (word.val : ℚ)/2^32

theorem uniform_nonnegative (word : Word) : 0 ≤ uniform word := by
  unfold uniform
  positivity

theorem uniform_lt_one (word : Word) : uniform word < 1 := by
  unfold uniform
  apply (div_lt_one (show (0 : ℚ) < 2^32 by positivity)).mpr
  exact_mod_cast word.isLt

/-- Bisection compares only rational outward CDF bounds. Its returned lower
endpoint is materialized, including at zero and the largest 32-bit word. -/
def lowerLoop (target : ℚ) : Nat → ℚ → ℚ → ℚ
  | 0,lower,_ => lower
  | fuel+1,lower,upper =>
      let middle := (lower+upper)/2
      if (ExponentialEnclosure.positiveCDFBounds middle).upper ≤ target then
        lowerLoop target fuel middle upper
      else lowerLoop target fuel lower middle

theorem lowerLoop_sound (target : ℚ) (fuel : Nat) (lower upper : ℚ)
    (hl : 0 ≤ lower) (hlu : lower ≤ upper) (hu : upper ≤ 32)
    (hc : ExponentialCDF.cdf lower ≤ (target : ℝ)) :
    0 ≤ lowerLoop target fuel lower upper ∧
      lowerLoop target fuel lower upper ≤ 32 ∧
      ExponentialCDF.cdf (lowerLoop target fuel lower upper) ≤ (target : ℝ) := by
  induction fuel generalizing lower upper with
  | zero => exact ⟨hl,hlu.trans hu,hc⟩
  | succ fuel ih =>
      rw [lowerLoop]
      split_ifs with h
      · have hm : 0 ≤ (lower+upper)/2 := by linarith
        have hp := (ExponentialEnclosure.positiveCDFBounds_sound ((lower+upper)/2) hm).2
        have ht : ((ExponentialEnclosure.positiveCDFBounds ((lower+upper)/2)).upper : ℝ) ≤ target := by exact_mod_cast h
        exact ih _ _ hm (by linarith) hu (hp.trans ht)
      · exact ih _ _ hl (by linarith) (by linarith) hc

def lower (word : Word) : ℚ := lowerLoop (uniform word) 64 0 32

theorem lower_sound (word : Word) : 0 ≤ lower word ∧ lower word ≤ 32 ∧
    (lower word : ℝ) ≤ ExponentialCDF.quantile (uniform word) := by
  have h := lowerLoop_sound (uniform word) 64 0 32 (by norm_num) (by norm_num) (le_refl _) (by
    rw [Rat.cast_zero,ExponentialCDF.cdf_zero]
    exact_mod_cast uniform_nonnegative word)
  refine ⟨h.1,h.2.1,?_⟩
  apply ExponentialCDF.cdf_strictMono.le_iff_le.mp
  rw [ExponentialCDF.cdf_quantile _ (by exact_mod_cast uniform_lt_one word)]
  exact h.2.2

@[fun_prop] theorem measurable_lower : Measurable lower := Measurable.of_discrete

end Stochastic.WatermarkScore
