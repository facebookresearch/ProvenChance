-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Gamma.Sum
public import Stochastic.Sampling.Exponential.Bounds
public import FloatLib.Numerics.Enclosure.Elementary.Proof
@[expose] public section

namespace Stochastic.WatermarkLogScore
open FloatLib.Numerics FloatLib.Numerics.Enclosure FloatLib.Numerics.RationalInterval

abbrev Word := Fin (2^32)
def uniform (word : Word) : ℚ := (word.val : ℚ)/2^32

theorem uniform_nonnegative (word : Word) : 0 ≤ uniform word := by unfold uniform; positivity

theorem uniform_lt_one (word : Word) : uniform word < 1 := by
  unfold uniform
  apply (div_lt_one (show (0 : ℚ) < 2^32 by positivity)).mpr
  exact_mod_cast word.isLt

/-- Cached rational endpoints for log two are shared by every native score. -/
def logTwo : RationalInterval := logSeries 2 63

def inverseTicket (word : Word) : ℚ := (1-uniform word)⁻¹

theorem inverseTicket_positive (word : Word) : 0 < inverseTicket word :=
  inv_pos.mpr (sub_pos.mpr (uniform_lt_one word))

theorem inverseTicket_atLeastOne (word : Word) : 1 ≤ inverseTicket word := by
  unfold inverseTicket
  exact (one_le_inv₀ (sub_pos.mpr (uniform_lt_one word))).mpr (by linarith [uniform_nonnegative word])

def scale (word : Word) : Nat := logScale (inverseTicket word)
def reduced (word : Word) : ℚ := inverseTicket word/2^(scale word)

def interval (word : Word) : RationalInterval :=
  let small := logSeries (reduced word) 63
  small.add (logTwo.scaleNonnegative (scale word))

theorem reduced_bounds (word : Word) : 1 ≤ reduced word ∧ reduced word < 2 :=
  div_logScale_bounds _ (inverseTicket_atLeastOne word)

theorem interval_sound (word : Word) :
    (interval word).Contains (Stochastic.ExponentialCDF.quantile (uniform word)) := by
  have hl := contains_logSeries (reduced word) 63 (lt_of_lt_of_le (by norm_num) (reduced_bounds word).1)
  have ht := contains_scaleNonnegative (contains_logSeries 2 63 (by norm_num))
    (factor := (scale word : ℚ)) (by positivity)
  have h := contains_add hl ht
  have he : Real.log (reduced word : ℝ)+(scale word : ℝ)*Real.log 2 =
      Stochastic.ExponentialCDF.quantile (uniform word) := by
    rw [reduced,scale,log_reduction_identity _ (inverseTicket_positive word),inverseTicket,
      Rat.cast_inv,Real.log_inv]
    unfold Stochastic.ExponentialCDF.quantile
    simp only [Rat.cast_sub,Rat.cast_one]
  simpa only [interval,logTwo,Rat.cast_natCast,Rat.cast_ofNat,he] using! h

/-- Native scoring uses a materialized lower logarithm endpoint and no Float log. -/
def lower (word : Word) : ℚ := max 0 (interval word).lo

theorem lower_nonnegative (word : Word) : 0 ≤ lower word := le_max_left _ _

theorem lower_sound (word : Word) : (lower word : ℝ) ≤ ExponentialCDF.quantile (uniform word) := by
  rw [lower,Rat.cast_max,Rat.cast_zero]
  exact max_le (ExponentialCDF.quantile_nonnegative _
    (by exact_mod_cast uniform_nonnegative word) (by exact_mod_cast uniform_lt_one word))
    (interval_sound word).1

end Stochastic.WatermarkLogScore
