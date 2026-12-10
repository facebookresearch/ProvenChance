-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.VarianceSum
public import Stochastic.Statistics.PowerTailMin
@[expose] public section

namespace Stochastic.WatermarkRefined
open MeasureTheory Numeric
open scoped BigOperators ENNReal

def score {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (source : EntropyVector.Words W) : ℚ :=
  let counter := NativeEven.counter source
  let replies := Vector.ofFn (fun i => counter (points i))
  ∑ i : Fin N, WatermarkBoundedLogScore.lower replies[i.val]

theorem score_cast {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (source : EntropyVector.Words W) :
    (score points source:ℝ) = ∑ i, WatermarkScoreMean.data (BinaryGenerator.seededIndex source (points i)) := by
  simp only [score,Rat.cast_sum,Vector.getElem_ofFn,
    NativeEven.counter_eq,WatermarkScoreMean.data]

@[fun_prop] theorem measurable_score {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal) :
    Measurable (score (W := W) points) := by
  have he : score (W := W) points = (fun words : Fin N → WatermarkScore.Word => ∑ i, WatermarkBoundedLogScore.lower (words i)) ∘
      (fun source => fun i => BinaryGenerator.seededIndex source (points i)) := by
    funext source
    simp only [score,Function.comp_def,Vector.getElem_ofFn,NativeEven.counter_eq]
  rw [he]
  exact (Measurable.of_discrete (f := fun words : Fin N → WatermarkScore.Word => ∑ i, WatermarkBoundedLogScore.lower (words i))).comp (BinaryGenerator.measurable_tuple points)

theorem centered_lower {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (source : EntropyVector.Words W) : (score points source:ℝ)-(N:ℝ) ≤ WatermarkVariance.centeredSum points source := by
  have he : WatermarkVariance.centeredSum points source = (score points source:ℝ)-
      (N:ℝ)*BinaryMoments.wordProgram.expect WatermarkScoreMean.data := by
    simp only [WatermarkVariance.centeredSum,BinaryMoments.observable,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,score_cast]
  rw [he]
  have hm := mul_le_mul_of_nonneg_left WatermarkScoreMean.mean_le_one (Nat.cast_nonneg N : (0:ℝ)≤N)
  linarith

theorem even_moment {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (m : Nat) (hm : 0<m) (hmW : m≤W)
    (field_budget : W*2≤BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).expect (fun source => WatermarkVariance.centeredSum points source^(2*m)) ≤
      (WatermarkMomentPValue.bound N m:ℝ) := by
  have h := BinaryMoments.weighted_even_moment hm hmW field_budget points distinct
    (fun _ => WatermarkScoreMean.data) (fun _ => (32:ℝ)) (fun _ => by norm_num)
    (fun _ word => WatermarkScoreMean.data_bounded word) (fun _ => (1:ℝ))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have he : (WatermarkMomentPValue.bound N m:ℝ)=2*(6*(m:ℝ))^m*((N:ℝ)*32^2)^m := by
    unfold WatermarkMomentPValue.bound
    push_cast
    norm_num
  rw [he]
  exact h

def varianceBound (N : Nat) : ℚ := 32*N

theorem varianceBound_positive (N : Nat) (hN : 0<N) : 0<varianceBound N := by
  unfold varianceBound
  positivity

def native {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal) (hN : 0<N)
    (m : Nat) (source : EntropyVector.Words W) : Float :=
  PowerTailMin.native N 1 m (varianceBound N) (WatermarkMomentPValue.bound N m)
    (varianceBound_positive N hN) (WatermarkMomentPValue.bound_positive N m hN) (score points source)

theorem native_finite {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal) (hN : 0<N)
    (m : Nat) (source : EntropyVector.Words W) : (native points hN m source).isFinite=true :=
  PowerTailMin.native_finite _ _ _ _ _ _ _ _

/-- A single exact score chooses the tighter variance and even-moment envelope.
Both bounds are derived from the actual polynomial key law; upward binary64
rounding preserves calibration without an additional multiplicity factor. -/
theorem calibrated {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points)
    (hN : 0<N) (m : Nat) (hm : 0<m) (hmW : m≤W) (field_budget : W*2≤BinaryGenerator.cardinal)
    (alpha : ℝ) (h0 : 0≤alpha) (h1 : alpha≤1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | IEEE.real (native points hN m source)≤alpha} ≤
      ENNReal.ofReal alpha := by
  have hW : 0<W := lt_of_lt_of_le hm hmW
  have hv := WatermarkVariance.centeredSum_second_moment hW field_budget points distinct
  have hv' : (EntropyVector.seedProgram W).expect
      (fun source => WatermarkVariance.centeredSum points source^(2*1)) ≤ (varianceBound N:ℝ) := by
    simpa only [varianceBound,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,mul_comm] using! hv
  exact PowerTailMin.native_calibrated (EntropyVector.seedProgram W) N 1 m
    (varianceBound N) (WatermarkMomentPValue.bound N m) (varianceBound_positive N hN)
    (WatermarkMomentPValue.bound_positive N m hN) (score points) (measurable_score points)
    (WatermarkVariance.centeredSum points) (centered_lower points) hv'
    (even_moment points distinct m hm hmW field_budget) alpha h0 h1

end Stochastic.WatermarkRefined
