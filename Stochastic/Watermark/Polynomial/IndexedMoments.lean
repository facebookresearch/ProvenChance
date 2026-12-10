-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Source
@[expose] public section

namespace Stochastic.WatermarkPolynomialIndexed
open MeasureTheory Numeric
open scoped ENNReal BigOperators

structure Plan (Context : Type*) (n W : Nat) where
  base : WatermarkPolynomial.KeyPlan Context n W
  identifiers : Vector (Fin BinaryGenerator.cardinal) (n+1)
  distinct : Function.Injective (fun i : Fin (n+1) => identifiers[i.val])

def points {Context : Type*} {n W : Nat} (plan : Plan Context n W) :
    Fin (n+1) → Fin BinaryGenerator.cardinal := fun i => plan.identifiers[i.val]

def checked {Context : Type*} {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W)
    (identifiers : Vector (Fin BinaryGenerator.cardinal) (n+1)) : Option (Plan Context n W) :=
  if h : Function.Injective (fun i : Fin (n+1) => identifiers[i.val]) then some ⟨base,identifiers,h⟩ else none

theorem points_injective {Context : Type*} {n W : Nat} (plan : Plan Context n W) :
    Function.Injective (points plan) := plan.distinct

theorem identifiers_exact {Context : Type*} {n W : Nat} (plan : Plan Context n W) (i j : Fin (n+1)) :
    points plan i = points plan j ↔ plan.base.document.at i = plan.base.document.at j := by
  constructor
  · intro h
    rw [(points_injective plan) h]
  · intro h
    rw [plan.base.document.at_injective h]

def wordVector {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : Vector WatermarkScore.Word (n+1) :=
  let counter := NativeEven.counter source
  Vector.ofFn (fun i => counter (points plan i))

theorem wordVector_correct {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) (i : Fin (n+1)) :
    (wordVector plan source)[i.val] = BinaryGenerator.seededIndex source (points plan i) := by
  simp only [wordVector,Vector.getElem_ofFn,NativeEven.counter_eq]

noncomputable def centered {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : ℝ :=
  ∑ i : Fin (n+1), BinaryMoments.observable (points plan)
    (fun _ => WatermarkScoreMean.data) i source

def score {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : ℚ :=
  let replies := wordVector plan source
  WatermarkBoundedKernel.score (fun i : Fin (n+1) => replies[i.val])

@[fun_prop] theorem measurable_score {Context : Type*} {n W : Nat} (plan : Plan Context n W) :
    Measurable (score (W := W) plan) := by
  have he : score (W := W) plan = WatermarkBoundedKernel.score ∘
      (fun source => fun i : Fin (n+1) => BinaryGenerator.seededIndex source (points plan i)) := by
    funext source
    simp only [score,wordVector_correct,Function.comp_def]
  rw [he]
  exact (Measurable.of_discrete (f := WatermarkBoundedKernel.score)).comp
    (BinaryGenerator.measurable_tuple (points plan))

theorem score_cast {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) :
    (score plan source : ℝ) = ∑ i : Fin (n+1),
      WatermarkScoreMean.data (BinaryGenerator.seededIndex source (points plan i)) := by
  simp only [score,WatermarkBoundedKernel.score,Rat.cast_sum,wordVector_correct,WatermarkScoreMean.data]

theorem centered_eq {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) :
    centered plan source = (score plan source : ℝ)-
      (n+1 : ℝ)*BinaryMoments.wordProgram.expect WatermarkScoreMean.data := by
  simp only [centered,BinaryMoments.observable,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,score_cast]

theorem centered_lower {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : (score plan source : ℝ)-(n+1 : ℝ) ≤ centered plan source := by
  rw [centered_eq]
  have h := mul_le_mul_of_nonneg_left WatermarkScoreMean.mean_le_one
    (show (0 : ℝ) ≤ n+1 by positivity)
  linarith

/-- Even moments of the entire actual polynomial score vector are bounded
through the coefficient budget, even when the vector is longer than the budget. -/
theorem even_moment {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (m : Nat) (hm : 0 < m) (hmW : m ≤ W) (field_budget : W*2 ≤ BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).expect (fun source => centered plan source^(2*m)) ≤
      (WatermarkMomentPValue.bound (n+1) m : ℝ) := by
  have h := BinaryMoments.weighted_even_moment hm hmW field_budget
    (points plan) (points_injective plan) (fun _ => WatermarkScoreMean.data)
    (fun _ => (32 : ℝ)) (fun _ => by norm_num)
    (fun _ word => WatermarkScoreMean.data_bounded word) (fun _ => (1 : ℝ))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have he : (WatermarkMomentPValue.bound (n+1) m : ℝ) =
      2*(6*(m : ℝ))^m*((((n+1 : Nat) : ℝ))*32^2)^m := by
    unfold WatermarkMomentPValue.bound
    push_cast
    norm_num
  rw [he]
  exact h

def momentNative {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (m : Nat) (source : EntropyVector.Words W) : Float :=
  WatermarkMomentPValue.native (n+1) m (by omega) (score plan source)

theorem momentNative_finite {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (m : Nat) (source : EntropyVector.Words W) : (momentNative plan m source).isFinite = true :=
  WatermarkMomentPValue.native_finite _ _ _ _

@[fun_prop] theorem measurable_momentNative {Context : Type*} {n W : Nat}
    (plan : Plan Context n W) (m : Nat) : Measurable (momentNative (W := W) plan m) :=
  (Measurable.of_discrete (f := WatermarkMomentPValue.native (n+1) m (by omega))).comp (measurable_score plan)

/-- Calibration of the actual executed bounded-logarithm statistic with only
2W-wise coefficient laws. The full document may have up to 4096 distinct contexts. -/
theorem moment_calibrated {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (m : Nat) (hm : 0 < m) (hmW : m ≤ W) (field_budget : W*2 ≤ BinaryGenerator.cardinal)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure
      {source | IEEE.real (momentNative plan m source) ≤ alpha} ≤ ENNReal.ofReal alpha := by
  have hmset : MeasurableSet {source : EntropyVector.Words W | IEEE.real (momentNative plan m source) ≤ alpha} :=
    measurableSet_le ((Measurable.of_discrete (f := IEEE.real)).comp (measurable_momentNative plan m)) measurable_const
  have hcenter (source : EntropyVector.Words W) :
      (score plan source : ℝ)-((n+1 : Nat) : ℝ) ≤ centered plan source := by
    simpa only [Nat.cast_add,Nat.cast_one] using! centered_lower plan source
  have h := WatermarkMomentPValue.calibrated_real (EntropyVector.seedProgram W) (n+1) m (by omega)
    (score plan) (centered plan) hcenter (even_moment plan m hm hmW field_budget)
    alpha h0 h1 hmset
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmset,← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

end Stochastic.WatermarkPolynomialIndexed
