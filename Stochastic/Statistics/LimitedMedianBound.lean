-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.LimitedMedianMoments
@[expose] public section
namespace Stochastic.LimitedMedian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [DiscreteMeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def shiftedBad (mean epsilon : ℝ) (estimate : α → ℝ) (value : α) : ℝ :=
  Statistics.badIndicator mean epsilon (estimate value)-1/2

omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
theorem shiftedBad_bound (mean epsilon : ℝ) (estimate : α → ℝ) (value : α) :
    |shiftedBad mean epsilon estimate value| ≤ 1/2 := by
  unfold shiftedBad Statistics.badIndicator
  split <;> norm_num

noncomputable def bound (rows m : Nat) : ℝ :=
  2*(6*(m : ℝ))^m*((rows : ℝ)/4)^m/((rows : ℝ)/4)^(2*m)

theorem median_bound (half m : Nat) (hm : 0 < m) (p : Program α)
    (X : Fin (2*half+1) → Ω → α) (hX : ∀ i, Measurable (X i))
    (hindependent : LimitedIndependent (2*m) X μ)
    (hlaw : ∀ i, μ.map (X i)=p.law.toMeasure)
    (estimate : Fin (2*half+1) → α → ℝ) (mean epsilon : ℝ)
    (hfail : ∀ i, p.law.toMeasure {value | epsilon ≤ |estimate i value-mean|} ≤
      ENNReal.ofReal (1/4 : ℝ)) :
    μ {omega | epsilon ≤ |Statistics.median half (fun i => estimate i (X i omega))-mean|} ≤
      ENNReal.ofReal (bound (2*half+1) m) := by
  classical
  let q (i : Fin (2*half+1)) : ℝ :=
    p.expect (fun value => Statistics.badIndicator mean epsilon (estimate i value))
  let data (i : Fin (2*half+1)) := shiftedBad mean epsilon (estimate i)
  have hq (i : Fin (2*half+1)) : q i ≤ 1/4 := by
    have he : q i=p.law.toMeasure.real {value | epsilon ≤ |estimate i value-mean|} := by
      rw [show q i=∫ value, Statistics.badIndicator mean epsilon (estimate i value) ∂p.law.toMeasure
        from Program.expect_eq_integral p _]
      exact Statistics.indicator_expectation Measurable.of_discrete mean epsilon
    rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfail i)).trans_eq (by norm_num)
  have hdata : ∀ i value, |data i value| ≤ 1/2 := fun i value =>
    shiftedBad_bound mean epsilon (estimate i) value
  have hc (i : Fin (2*half+1)) (omega : Ω) :
      centered p X data i omega=Statistics.badIndicator mean epsilon (estimate i (X i omega))-q i := by
    have he : p.expect (data i)=q i-1/2 := by
      calc
        _ = p.expect (fun value => Statistics.badIndicator mean epsilon (estimate i value))-
            p.expect (fun _ => (1/2 : ℝ)) := by
          with_unfolding_all exact (Program.expect_sub p
            (fun value => Statistics.badIndicator mean epsilon (estimate i value)) (fun _ => (1/2 : ℝ)))
        _ = _ := by rw [Program.expect_const]
    simp only [centered,he]
    change (Statistics.badIndicator mean epsilon (estimate i (X i omega))-1/2)-(q i-1/2)=_
    ring
  have hmom := centered_even_moment p X hm hX hindependent hlaw data (fun _ => 1/2)
    (fun _ => by norm_num) hdata (fun _ => 1)
  norm_num only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hmom
  let threshold : ℝ := ((2*half+1 : Nat) : ℝ)/4
  have hmom' : (∫ omega, (∑ i : Fin (2*half+1), centered p X data i omega)^(2*m) ∂μ) ≤
      2*(6*(m : ℝ))^m*threshold^m := by
    with_unfolding_all simpa only [mul_one_div,threshold] using hmom
  have ht : 0 < threshold := by dsimp [threshold]; positivity
  have hsub : {omega | epsilon ≤ |Statistics.median half (fun i => estimate i (X i omega))-mean|} ⊆
      {omega | threshold^(2*m) ≤ (∑ i : Fin (2*half+1), centered p X data i omega)^(2*m)} := by
    intro omega hbad
    have hcount := Statistics.median_bad_count half (fun i => estimate i (X i omega)) mean epsilon hbad
    have hcs : ((List.ofFn (fun i => estimate i (X i omega))).countP
        (fun value => decide (epsilon ≤ |value-mean|)) : ℝ)=
        ∑ i : Fin (2*half+1), Statistics.badIndicator mean epsilon (estimate i (X i omega)) := by
      rw [Statistics.countP_ofFn]
      simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        Statistics.badIndicator,Bool.decide_iff]
    have hcast := Nat.cast_le (α := ℝ).mpr hcount
    rw [hcs] at hcast
    have hqs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (2*half+1)))) => hq i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hqs
    have hsum : threshold ≤ ∑ i : Fin (2*half+1), centered p X data i omega := by
      simp only [hc,Finset.sum_sub_distrib,threshold]
      norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at *
      linarith
    exact pow_le_pow_left₀ ht.le hsum (2*m)
  have hnonneg : ∀ omega : Ω, 0 ≤ (∑ i : Fin (2*half+1), centered p X data i omega)^(2*m) := by
    intro omega
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hind : LimitedIndependent (2*m) (centered p X data) μ :=
    hindependent.comp (fun i value => data i value-p.expect (data i)) (fun _ => Measurable.of_discrete)
  have hint : Integrable (fun omega => (∑ i : Fin (2*half+1), centered p X data i omega)^(2*m)) μ := by
    simpa only [one_mul] using MomentPolynomial.integrable_weighted_sum_power (fun _ => 1) hind le_rfl
      (fun i => centered_memLp p X hX data (fun _ => 1/2) hdata i (2*m))
  have hmark := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnonneg) hint (threshold^(2*m))
  have hmeasure := measureReal_mono (μ := μ) hsub
  have htail : μ.real {omega | epsilon ≤ |Statistics.median half (fun i => estimate i (X i omega))-mean|} ≤
      bound (2*half+1) m := by
    change μ.real {omega | epsilon ≤ |Statistics.median half (fun i => estimate i (X i omega))-mean|} ≤
      (2*(6*(m : ℝ))^m*threshold^m)/(threshold^(2*m))
    apply (le_div_iff₀ (pow_pos ht (2*m))).mpr
    have hs := (mul_le_mul_of_nonneg_left hmeasure (pow_nonneg ht.le (2*m))).trans hmark
    calc
      _ = threshold^(2*m)*μ.real {omega |
          epsilon ≤ |Statistics.median half (fun i => estimate i (X i omega))-mean|} := mul_comm _ _
      _ ≤ _ := hs.trans hmom' 
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal htail

end Stochastic.LimitedMedian
