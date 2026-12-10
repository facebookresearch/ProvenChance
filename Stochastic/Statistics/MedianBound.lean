-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.Median

@[expose] public section

namespace Stochastic.Statistics

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A conservative, exact rational report for the exponential amplification
bound. No native approximation to `exp` is used in a statistical certificate. -/
theorem amplification_rational (blocks : Nat) :
    Real.exp (-(blocks : ℝ) / 8) ≤ (((8 / 9 : ℚ) ^ blocks : ℚ) : ℝ) := by
  have h : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith [Real.add_one_le_exp (1 / 8 : ℝ)]
  calc
    _ = Real.exp (-(1 / 8 : ℝ)) ^ blocks := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ (8 / 9 : ℝ) ^ blocks := pow_le_pow_left₀ (Real.exp_pos _).le h _
    _ = _ := by push_cast; rfl

noncomputable def badIndicator (mean ε : ℝ) (x : ℝ) : ℝ :=
  if ε ≤ |x-mean| then 1 else 0

theorem badIndicator_measurable (mean ε : ℝ) : Measurable (badIndicator mean ε) := by
  unfold badIndicator
  exact measurable_const.ite (measurableSet_le measurable_const
    (show Measurable (fun x : ℝ => |x-mean|) by
      simpa only [Real.norm_eq_abs, id_eq] using (measurable_id.sub_const mean).norm)) measurable_const

theorem badIndicator_mem (mean ε x : ℝ) : badIndicator mean ε x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold badIndicator
  split_ifs <;> norm_num

omit [IsProbabilityMeasure μ] in
theorem indicator_expectation {Y : Ω → ℝ} (hY : Measurable Y) (mean ε : ℝ) :
    (∫ ω, badIndicator mean ε (Y ω) ∂μ) = μ.real {ω | ε ≤ |Y ω-mean|} := by
  have hfun : (fun ω => badIndicator mean ε (Y ω)) =
      {ω | ε ≤ |Y ω-mean|}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    simp only [badIndicator, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hfun, integral_indicator_const 1 (measurableSet_le measurable_const
    (show Measurable (fun ω => |Y ω-mean|) by
      simpa only [Real.norm_eq_abs] using (hY.sub_const mean).norm))]
  simp only [smul_eq_mul, mul_one]

/-- Independent blocks amplify a one-quarter error bound exponentially.
Each block may be produced by a limited-independence generator; only the
blocks themselves must be independent. -/
theorem median_independent_bound (b : Nat) (Y : Fin (2*b+1) → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ) (mean ε : ℝ)
    (hb : ∀ i, μ {ω | ε ≤ |Y i ω-mean|} ≤ ENNReal.ofReal (1/4 : ℝ)) :
    μ {ω | ε ≤ |median b (fun i => Y i ω)-mean|} ≤
      ENNReal.ofReal (Real.exp (-((2*b+1 : Nat) : ℝ)/8)) := by
  classical
  let X (i : Fin (2*b+1)) (ω : Ω) := badIndicator mean ε (Y i ω)
  let q (i : Fin (2*b+1)) : ℝ := ∫ ω, X i ω ∂μ
  have hq (i : Fin (2*b+1)) : q i ≤ 1/4 := by
    rw [show q i = μ.real {ω | ε ≤ |Y i ω-mean|} from indicator_expectation (hY i) mean ε]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb i)).trans_eq (by norm_num)
  have hXm (i : Fin (2*b+1)) : Measurable (X i) := (badIndicator_measurable mean ε).comp (hY i)
  have hX : iIndepFun X μ := hi.comp (fun _ => badIndicator mean ε)
    (fun _ => badIndicator_measurable mean ε)
  have hc : iIndepFun (fun i ω => X i ω-q i) μ :=
    hX.comp (fun i x => x-q i) (fun _ => measurable_id.sub_const _)
  have hsg (i : Fin (2*b+1)) : HasSubgaussianMGF (fun ω => X i ω-q i) (1/4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X i) (hXm i).aemeasurable
      (Filter.Eventually.of_forall (fun ω => badIndicator_mem mean ε (Y i ω)))
    norm_num at h
    exact h
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hc (fun i _ => hsg i)
  have hn : (0 : ℝ) < (2*b+1 : Nat) := by positivity
  let t : ℝ := ((2*b+1 : Nat) : ℝ)/4
  have hsub : {ω | ε ≤ |median b (fun i => Y i ω)-mean|} ⊆
      {ω | t ≤ ∑ i : Fin (2*b+1), (X i ω-q i)} := by
    intro ω hω
    have hcount := median_bad_count b (fun i => Y i ω) mean ε hω
    have hcs : ((List.ofFn (fun i => Y i ω)).countP (fun x => decide (ε ≤ |x-mean|)) : ℝ) =
        ∑ i : Fin (2*b+1), X i ω := by
      rw [countP_ofFn]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, X, badIndicator,
        Bool.decide_iff]
    have hcast := Nat.cast_le (α := ℝ).mpr hcount
    rw [hcs] at hcast
    have hqs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (2*b+1)))) => hq i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hqs
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, t]
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at *
    linarith
  apply (measure_mono hsub).trans
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have h := hsum.measure_ge_le (ε := t) (by dsimp [t]; positivity)
  have he : -t^2 / (2 * (((2*b+1 : Nat) : ℝ) * (1/4))) = -((2*b+1 : Nat) : ℝ)/8 := by
    dsimp [t]
    field_simp [hn.ne']
    ring
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one, he] using h

end Stochastic.Statistics
