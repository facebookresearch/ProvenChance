-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.AllBounds
@[expose] public section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
namespace Stochastic.GaussianEnclosure
open GaussianSeries

theorem fast_remainder_two : remainder 2 (1/10^18) ≤ 1/10^90 := by with_unfolding_all decide
theorem fast_remainder_sixtyfour : remainder 64 1 ≤ 1/10^90 := by with_unfolding_all decide
theorem fast_remainder_onetwentyeight : remainder 128 3 ≤ 1/10^90 := by with_unfolding_all decide
theorem fast_remainder_tw_fiftysix : remainder 256 7 ≤ 1/10^90 := by with_unfolding_all decide

theorem valid_below_limit (n : Nat) (x limit : ℚ) (hx : 0 ≤ x) (hl : x ≤ limit)
    (hvalid : (limit^2/2 : ℚ)/(n+1) ≤ 1/2) : (x^2/2 : ℚ)/(n+1) ≤ 1/2 := by
  have hlimit : 0 ≤ limit := hx.trans hl
  apply le_trans (b := (limit^2/2 : ℚ)/(n+1)) ?_ hvalid
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

theorem precise_point_width (n : Nat) (x limit : ℚ) (hx : 0 ≤ x) (hl : x ≤ limit)
    (h14 : limit ≤ 14) (hvalid : (limit^2/2 : ℚ)/(n+1) ≤ 1/2)
    (hrem : remainder n limit ≤ 1/10^90) :
    (point preciseNormalization n x hx (valid_below_limit n x limit hx hl hvalid)).upper-
      (point preciseNormalization n x hx (valid_below_limit n x limit hx hl hvalid)).lower ≤ cdfBudget := by
  have h := point_width preciseNormalization n x hx (valid_below_limit n x limit hx hl hvalid)
  have hr := (remainder_mono n x limit hx hl).trans hrem
  have hn : 0 ≤ remainder n x := by unfold remainder; positivity
  have hc : preciseNormalization.upper ≤ 1 := by
    norm_num [preciseNormalization,GaussianConstants80.coefficientUpper]
  have hm := mul_le_mul_of_nonneg_right hc hn
  have hgap : preciseNormalization.upper-preciseNormalization.lower = 3/10^80 := by
    norm_num [preciseNormalization,GaussianConstants80.coefficientUpper,GaussianConstants80.coefficientLower]
  rw [hgap] at h
  unfold cdfBudget
  have hx14 := hl.trans h14
  nlinarith

def fastPositivePoint (x : ℚ) (hx : 0 ≤ x) (h14 : x ≤ 14) : GaussianBounds.Point :=
  if hs : x ≤ 1/10^18 then
    point preciseNormalization 2 x hx (valid_below_limit 2 x (1/10^18) hx hs (by norm_num))
  else if h1 : x ≤ 1 then
    point preciseNormalization 64 x hx (valid_below_limit 64 x 1 hx h1 (by norm_num))
  else if h3 : x ≤ 3 then
    point preciseNormalization 128 x hx (valid_below_limit 128 x 3 hx h3 (by norm_num))
  else if h7 : x ≤ 7 then
    point preciseNormalization 256 x hx (valid_below_limit 256 x 7 hx h7 (by norm_num))
  else point512 x hx h14

theorem fastPositivePoint_coordinate (x : ℚ) (hx : 0 ≤ x) (h14 : x ≤ 14) :
    (fastPositivePoint x hx h14).x = x := by
  unfold fastPositivePoint
  split_ifs <;> rfl

theorem fastPositivePoint_width (x : ℚ) (hx : 0 ≤ x) (h14 : x ≤ 14) :
    (fastPositivePoint x hx h14).upper-(fastPositivePoint x hx h14).lower ≤ cdfBudget := by
  unfold fastPositivePoint
  split_ifs with hs h1 h3 h7
  · exact precise_point_width 2 x (1/10^18) hx hs (by norm_num) (by norm_num) fast_remainder_two
  · exact precise_point_width 64 x 1 hx h1 (by norm_num) (by norm_num) fast_remainder_sixtyfour
  · exact precise_point_width 128 x 3 hx h3 (by norm_num) (by norm_num) fast_remainder_onetwentyeight
  · exact precise_point_width 256 x 7 hx h7 (by norm_num) (by norm_num) fast_remainder_tw_fiftysix
  · exact point512_width x hx h14

def fastBoundedPoint (x : ℚ) (h14 : |x| ≤ 14) : GaussianBounds.Point :=
  if hx : 0 ≤ x then fastPositivePoint x hx (abs_le.mp h14).2
  else GaussianBounds.reflect (fastPositivePoint (-x) (by linarith) (by
    rw [← abs_of_neg (lt_of_not_ge hx)]
    exact h14))

theorem fastBoundedPoint_coordinate (x : ℚ) (h14 : |x| ≤ 14) :
    (fastBoundedPoint x h14).x = x := by
  unfold fastBoundedPoint
  split_ifs
  · exact fastPositivePoint_coordinate _ _ _
  · dsimp only [GaussianBounds.reflect]
    rw [fastPositivePoint_coordinate,neg_neg]

theorem fastBoundedPoint_width (x : ℚ) (h14 : |x| ≤ 14) :
    (fastBoundedPoint x h14).upper-(fastBoundedPoint x h14).lower ≤ cdfBudget := by
  unfold fastBoundedPoint
  split_ifs
  · exact fastPositivePoint_width _ _ _
  · have h := fastPositivePoint_width (-x) (by linarith) (by
      rw [← abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ x›)]
      exact h14)
    dsimp only [GaussianBounds.reflect]
    linarith

def fastBounds (x : ℚ) : PartialCDFSearch.RawBounds :=
  if hx : |x| ≤ 14 then
    let point := fastBoundedPoint x hx
    ⟨point.lower,point.upper⟩
  else allBounds x

theorem fastBounds_sound (x : ℚ) :
    ((fastBounds x).lower : ℝ) ≤ GaussianCDF.cdf x ∧
      GaussianCDF.cdf x ≤ ((fastBounds x).upper : ℝ) := by
  unfold fastBounds
  split_ifs with hx
  · have h := (fastBoundedPoint x hx).sound
    rw [fastBoundedPoint_coordinate] at h
    exact h
  · exact allBounds_sound x

theorem fastBounds_central_width (x : ℚ)
    (hl : tailBudget < (fastBounds x).upper) (hu : (fastBounds x).lower < 1-tailBudget) :
    (fastBounds x).upper-(fastBounds x).lower ≤ cdfBudget := by
  unfold fastBounds at hl hu ⊢
  split_ifs at hl hu ⊢
  · exact fastBoundedPoint_width _ _
  · exact allBounds_central_width x hl hu

end Stochastic.GaussianEnclosure
