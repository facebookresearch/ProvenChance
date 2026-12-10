-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.Enclosure
public import Stochastic.Sampling.Gaussian.Constants
public import Stochastic.Sampling.Gaussian.Tail
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 4096
namespace Stochastic.GaussianEnclosure
open MeasureTheory GaussianSeries

def preciseNormalization : Normalization where
  lower := GaussianConstants80.coefficientLower
  upper := GaussianConstants80.coefficientUpper
  nonneg := by norm_num [GaussianConstants80.coefficientLower]
  sound := GaussianConstants80.coefficient_bounds

theorem remainder_mono (n : Nat) (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    remainder n x ≤ remainder n y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold remainder
  gcongr

theorem remainder_512_fourteen : remainder 512 14 ≤ 1/10^120 := by
  with_unfolding_all decide

theorem valid_512 (x : ℚ) (hx : 0 ≤ x) (h14 : x ≤ 14) :
    (x^2/2 : ℚ)/(512+1) ≤ 1/2 := by
  apply (div_le_iff₀ (by norm_num : (0 : ℚ)<512+1)).mpr
  nlinarith

def point512 (x : ℚ) (hx : 0 ≤ x) (h14 : x ≤ 14) : GaussianBounds.Point :=
  point preciseNormalization 512 x hx (valid_512 x hx h14)

theorem point512_width (x : ℚ) (hx : 0 ≤ x) (h14 : x ≤ 14) :
    (point512 x hx h14).upper-(point512 x hx h14).lower ≤ 1/10^78 := by
  have h := point_width preciseNormalization 512 x hx (valid_512 x hx h14)
  have hr := (remainder_mono 512 x 14 hx h14).trans remainder_512_fourteen
  have hn : 0 ≤ remainder 512 x := by unfold remainder; positivity
  have hc : preciseNormalization.upper ≤ 1 := by
    norm_num [preciseNormalization,GaussianConstants80.coefficientUpper]
  have hm := mul_le_mul_of_nonneg_right hc hn
  have hgap : preciseNormalization.upper-preciseNormalization.lower = 3/10^80 := by
    norm_num [preciseNormalization,GaussianConstants80.coefficientUpper,GaussianConstants80.coefficientLower]
  rw [hgap] at h
  change (point preciseNormalization 512 x hx (valid_512 x hx h14)).upper-
    (point preciseNormalization 512 x hx (valid_512 x hx h14)).lower ≤ _
  nlinarith

/-- Tiny inputs use the Lipschitz enclosure instead of a large rational series. -/
def boundedPoint512 (x : ℚ) (h14 : |x| ≤ 14) : GaussianBounds.Point :=
  if hs : |x| ≤ 1/10^80 then nearOrigin x
  else if hx : 0 ≤ x then point512 x hx ((abs_le.mp h14).2)
  else GaussianBounds.reflect (point512 (-x) (by linarith) (by
    rw [← abs_of_neg (lt_of_not_ge hx)]
    exact h14))

theorem boundedPoint512_coordinate (x : ℚ) (h14 : |x| ≤ 14) :
    (boundedPoint512 x h14).x = x := by
  unfold boundedPoint512
  split_ifs <;> simp only [nearOrigin,point512,point,GaussianBounds.reflect,neg_neg]

theorem boundedPoint512_width (x : ℚ) (h14 : |x| ≤ 14) :
    (boundedPoint512 x h14).upper-(boundedPoint512 x h14).lower ≤ 1/10^78 := by
  unfold boundedPoint512
  split_ifs with hs hx
  · dsimp only [nearOrigin]
    linarith
  · exact point512_width x hx ((abs_le.mp h14).2)
  · have h := point512_width (-x) (by linarith) (by
      rw [← abs_of_neg (lt_of_not_ge hx)]
      exact h14)
    dsimp only [GaussianBounds.reflect]
    linarith

end Stochastic.GaussianEnclosure
