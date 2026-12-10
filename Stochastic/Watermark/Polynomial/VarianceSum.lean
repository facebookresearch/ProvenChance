-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Variance
@[expose] public section

namespace Stochastic.WatermarkVariance
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def centeredSum {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (source : EntropyVector.Words W) : ℝ :=
  ∑ i, BinaryMoments.observable points (fun _ => WatermarkScoreMean.data) i source

theorem coordinate_expect {W N : Nat} (hW : 0 < W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (i : Fin N) :
    (EntropyVector.seedProgram W).expect
      (BinaryMoments.observable points (fun _ => WatermarkScoreMean.data) i) = 0 := by
  rw [Program.expect_eq_integral]
  have h := BinaryMoments.marginal_moments hW hbudget points (fun _ => WatermarkScoreMean.data) i 1
  simp only [pow_one] at h
  have hr : (Program.iid N BinaryMoments.wordProgram).expect
      (FiniteIIDMoments.reference BinaryMoments.wordProgram (fun _ => WatermarkScoreMean.data) i)=0 := by
    unfold FiniteIIDMoments.reference
    dsimp only
    rw [Program.expect_sub,FiniteIIDMoments.coordinate_expect,Program.expect_const,sub_self]
  rw [Program.expect_eq_integral] at hr
  exact h.trans hr

theorem centeredSum_expect {W N : Nat} (hW : 0 < W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).expect (centeredSum points) = 0 := by
  unfold centeredSum
  rw [Program.expect_sum]
  simp only [coordinate_expect hW hbudget,Finset.sum_const_zero]

@[fun_prop] theorem measurable_centeredSum {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal) :
    Measurable (centeredSum (W := W) points) :=
  Finset.measurable_sum _ (fun i _ => BinaryMoments.observable_measurable points _ i)

/-- The actual pairwise polynomial law bounds the whole centered score sum
by 32*N. No full-vector IID hypothesis is required for long documents. -/
theorem centeredSum_second_moment {W N : Nat} (hW : 0 < W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points) :
    (EntropyVector.seedProgram W).expect (fun source => centeredSum points source^2) ≤ (N : ℝ)*32 := by
  let X := BinaryMoments.observable (W := W) points (fun _ => WatermarkScoreMean.data)
  have hvar := IndepFun.variance_sum (s := Finset.univ) (X := X)
    (μ := (EntropyVector.seedProgram W).law.toMeasure)
    (fun i _ => BinaryMoments.observable_memLp points _ (fun _ => (32 : ℝ))
      (fun _ word => WatermarkScoreMean.data_bounded word) i 2)
    (fun i _ j _ hij => (BinaryMoments.limited_independent hbudget points distinct
      (fun _ => WatermarkScoreMean.data)).independent (by omega) i j hij)
  have hf : (∑ i, X i) = centeredSum (W := W) points := by
    funext source
    simp only [Finset.sum_apply,centeredSum,X]
  rw [hf] at hvar
  have bound : variance (centeredSum (W := W) points) (EntropyVector.seedProgram W).law.toMeasure ≤ (N : ℝ)*32 := by
    rw [hvar]
    calc
      _ ≤ ∑ _ : Fin N, (32 : ℝ) := Finset.sum_le_sum (fun i _ => coordinate_variance hW hbudget points i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he := variance_eq_integral (μ := (EntropyVector.seedProgram W).law.toMeasure)
    (measurable_centeredSum (W := W) points).aemeasurable
  have hmean : (∫ source, centeredSum points source ∂(EntropyVector.seedProgram W).law.toMeasure)=0 := by
    rw [← Program.expect_eq_integral]
    exact centeredSum_expect hW hbudget points
  rw [hmean] at he
  simp only [sub_zero] at he
  rw [Program.expect_eq_integral,← he]
  exact bound

end Stochastic.WatermarkVariance
