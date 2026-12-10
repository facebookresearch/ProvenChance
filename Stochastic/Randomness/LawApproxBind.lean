-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.Approximation
@[expose] public section

namespace Stochastic.LawApproximation
open scoped BigOperators ENNReal
variable {α β : Type*}

/-- An all-event additive defect controls the entire positive mass difference,
rather than paying that defect separately at every possible result. -/
theorem sum_excess_le [Fintype α] {actual ideal : PMF α} {slack : ENNReal}
    (h : LawApproximation actual ideal 1 slack) :
    (∑ value, (actual value-ideal value)) ≤ slack := by
  classical
  let excess : Finset α := Finset.univ.filter (fun value => ideal value < actual value)
  have hb := h.event_bound (excess : Set α)
  simp only [one_mul,PMF.toOuterMeasure_apply_finset] at hb
  have hid : (∑ value ∈ excess, actual value) =
      (∑ value ∈ excess, ideal value)+(∑ value ∈ excess, (actual value-ideal value)) := by
    calc
      _ = ∑ value ∈ excess, (ideal value+(actual value-ideal value)) := by
        apply Finset.sum_congr rfl
        intro value hv
        have hv' : ideal value ≤ actual value := (Finset.mem_filter.mp hv).2.le
        exact (add_tsub_cancel_of_le hv').symm
      _ = _ := Finset.sum_add_distrib
  rw [hid] at hb
  have hfinite : (∑ value ∈ excess, ideal value) ≠ ∞ := by
    rw [← PMF.toOuterMeasure_apply_finset]
    exact ne_of_lt ((probability_le_one ideal (excess : Set α)).trans_lt (by simp))
  have hsmall := (ENNReal.add_le_add_iff_left hfinite).mp hb
  have hs : (∑ value, (actual value-ideal value)) =
      ∑ value ∈ excess, (actual value-ideal value) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro value _ hv
    have hv' : ¬ideal value < actual value := by simpa only [excess,Finset.mem_filter,
      Finset.mem_univ,true_and] using hv
    exact tsub_eq_zero_of_le (le_of_not_gt hv')
  rw [hs]
  exact hsmall

/-- A bounded statistical test inherits one all-event defect. This is the
integration rule needed to compose adaptive sampling kernels. -/
theorem bounded_test [Fintype α] {actual ideal : PMF α} {slack : ENNReal}
    (h : LawApproximation actual ideal 1 slack) (test : α → ENNReal)
    (htest : ∀ value, test value ≤ 1) :
    (∑ value, actual value*test value) ≤ (∑ value, ideal value*test value)+slack := by
  calc
    _ ≤ ∑ value, (ideal value+(actual value-ideal value))*test value := by
      apply Finset.sum_le_sum
      intro value _
      exact mul_le_mul' le_add_tsub le_rfl
    _ = (∑ value, ideal value*test value)+
        (∑ value, (actual value-ideal value)*test value) := by
      simp only [add_mul,Finset.sum_add_distrib]
    _ ≤ (∑ value, ideal value*test value)+(∑ value, (actual value-ideal value)) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro value _
      simpa only [mul_one] using mul_le_mul' le_rfl (htest value)
    _ ≤ (∑ value, ideal value*test value)+slack := add_le_add le_rfl (sum_excess_le h)

/-- Additive all-event defects compose through an adaptive finite-state bind.
The continuation may depend on the sampled result. -/
theorem bind_finite [Fintype α] {actual ideal : PMF α}
    {native reference : α → PMF β} {slack nextSlack : ENNReal}
    (h : LawApproximation actual ideal 1 slack)
    (hnext : ∀ value, LawApproximation (native value) (reference value) 1 nextSlack) :
    LawApproximation (actual.bind native) (ideal.bind reference) 1 (slack+nextSlack) := by
  constructor
  intro event
  simp only [one_mul,PMF.toOuterMeasure_bind_apply,tsum_fintype]
  have hsum : (∑ value, actual value) = 1 := by
    simpa only [tsum_fintype] using actual.tsum_coe
  calc
    _ ≤ ∑ value, actual value*((reference value).toOuterMeasure event+nextSlack) := by
      apply Finset.sum_le_sum
      intro value _
      exact mul_le_mul' le_rfl (by simpa only [one_mul] using (hnext value).event_bound event)
    _ = (∑ value, actual value*(reference value).toOuterMeasure event)+nextSlack := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul]
    _ ≤ ((∑ value, ideal value*(reference value).toOuterMeasure event)+slack)+nextSlack :=
      add_le_add (bounded_test h _ (fun value => probability_le_one (reference value) event)) le_rfl
    _ = _ := add_assoc _ _ _

end Stochastic.LawApproximation
