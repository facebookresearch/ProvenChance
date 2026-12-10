-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalCache

@[expose] public section
namespace Stochastic.CategoricalDigits
open Filter MeasureTheory
open scoped BigOperators ENNReal

/-- A normalized integer distribution permits both zero weights and a
single positive weight. The latter is sampled without any entropy read. -/
structure Weights (M : Nat) where
  weights : Fin M → Nat
  denominator : Nat
  positive : 0 < denominator
  normalized : ∑ i, weights i = denominator

theorem Weights.weight_le {M : Nat} (data : Weights M) (i : Fin M) :
    data.weights i ≤ data.denominator := by
  rw [← data.normalized]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def Weights.table {M : Nat} (data : Weights M) (h : ∀ i, data.weights i < data.denominator) : Table M :=
  ⟨data.weights,data.denominator,data.positive,data.normalized,h⟩

def Weights.purePredicate {M : Nat} (data : Weights M) (n : Nat) : Prop :=
  ∃ h : n < M, data.weights ⟨n,h⟩ = data.denominator

instance {M : Nat} (data : Weights M) : DecidablePred data.purePredicate := fun n =>
  if h : n < M then
    decidable_of_iff (data.weights ⟨n,h⟩ = data.denominator) (by
      unfold Weights.purePredicate
      simp only [h,exists_true_left])
  else isFalse (by rintro ⟨hn,_⟩; exact h hn)

theorem Weights.pure_exists {M : Nat} (data : Weights M)
    (h : ¬∀ i, data.weights i < data.denominator) : ∃ n, data.purePredicate n := by
  classical
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i.val,i.isLt,Nat.le_antisymm (data.weight_le i) hi⟩

def Weights.pureIndex {M : Nat} (data : Weights M)
    (h : ¬∀ i, data.weights i < data.denominator) : Fin M :=
  ⟨Nat.find (data.pure_exists h),(Nat.find_spec (data.pure_exists h)).choose⟩

theorem Weights.pureIndex_weight {M : Nat} (data : Weights M)
    (h : ¬∀ i, data.weights i < data.denominator) :
    data.weights (data.pureIndex h) = data.denominator :=
  (Nat.find_spec (data.pure_exists h)).choose_spec

theorem Weights.other_zero {M : Nat} (data : Weights M) (i : Fin M)
    (hi : data.weights i = data.denominator) (j : Fin M) (hji : j ≠ i) : data.weights j = 0 := by
  have hs : ∑ k ∈ Finset.univ.erase i, data.weights k = 0 := by
    have he := Finset.sum_erase_add Finset.univ data.weights (Finset.mem_univ i)
    rw [hi,data.normalized] at he
    omega
  have hle : data.weights j ≤ ∑ k ∈ Finset.univ.erase i, data.weights k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
  rw [hs] at hle
  exact Nat.eq_zero_of_le_zero hle

noncomputable def Weights.probability {M : Nat} (data : Weights M) (i : Fin M) : ℝ :=
  (data.weights i:ℝ)/(data.denominator:ℝ)

theorem Weights.pure_probability {M : Nat} (data : Weights M) (i : Fin M)
    (hi : data.weights i = data.denominator) (j : Fin M) :
    data.probability j = if j=i then 1 else 0 := by
  have hN : (data.denominator:ℝ) ≠ 0 := by exact_mod_cast data.positive.ne'
  by_cases hj : j=i
  · subst j
    simp only [Weights.probability,hi,↓reduceIte,div_self hN]
  · simp only [Weights.probability,data.other_zero i hi j hj,Nat.cast_zero,zero_div,ite_eq_right hj]

def Weights.sampler {M : Nat} (data : Weights M) (fuel : Nat) : BitProgram (Option (Fin M)) fuel :=
  if h : ∀ i, data.weights i < data.denominator then (data.table h).sampler fuel
  else .pure (some (data.pureIndex h))

noncomputable def Weights.outcome {M : Nat} (data : Weights M) (bits : Nat → Bool) : Option (Fin M) :=
  if h : ∀ i, data.weights i < data.denominator then (data.table h).outcome bits
  else some (data.pureIndex h)

noncomputable def Weights.entropy {M : Nat} (data : Weights M) : ℝ :=
  ∑ i, -data.probability i*Real.log (data.probability i)/Real.log 2

theorem Weights.pure_entropy {M : Nat} (data : Weights M) (i : Fin M)
    (hi : data.weights i = data.denominator) : data.entropy = 0 := by
  unfold Weights.entropy
  apply Finset.sum_eq_zero
  intro j _
  rw [data.pure_probability i hi j]
  split_ifs <;> norm_num

theorem Weights.measurable_outcome {M : Nat} (data : Weights M) : Measurable data.outcome := by
  unfold Weights.outcome
  split_ifs with h
  · exact (data.table h).measurable_outcome
  · exact measurable_const

theorem Weights.outcome_some_measure {M : Nat} (data : Weights M) (i : Fin M) :
    FairBitStream.measure {bits | data.outcome bits = some i} = ENNReal.ofReal (data.probability i) := by
  by_cases h : ∀ j, data.weights j < data.denominator
  · simp only [Weights.outcome,dite_eq_left h]
    exact (data.table h).outcome_some_measure i
  · simp only [Weights.outcome,dite_eq_right h]
    rw [data.pure_probability (data.pureIndex h) (data.pureIndex_weight h) i]
    by_cases hi : i=data.pureIndex h
    · simp only [hi,↓reduceIte,Set.ofPred_true,measure_univ,ENNReal.ofReal_one]
    · simp [hi,eq_comm]

theorem Weights.almost_sure_termination {M : Nat} (data : Weights M) :
    FairBitStream.measure {bits | data.outcome bits = none} = 0 := by
  by_cases h : ∀ j, data.weights j < data.denominator
  · simp only [Weights.outcome,dite_eq_left h]
    exact (data.table h).almost_sure_termination
  · simp [Weights.outcome,h]

noncomputable def Weights.queryCost {M : Nat} (data : Weights M) (bits : Nat → Bool) : ENNReal :=
  if h : ∀ j, data.weights j < data.denominator then (data.table h).queryCost bits else 0

theorem Weights.actual_entropy_window {M : Nat} (data : Weights M) :
    data.entropy ≤ (∫⁻ bits, data.queryCost bits ∂FairBitStream.measure).toReal ∧
      (∫⁻ bits, data.queryCost bits ∂FairBitStream.measure).toReal < data.entropy+2 := by
  by_cases h : ∀ j, data.weights j < data.denominator
  · simp only [Weights.queryCost,dite_eq_left h]
    exact (data.table h).actual_cost_entropy_window
  · rw [data.pure_entropy (data.pureIndex h) (data.pureIndex_weight h)]
    simp only [Weights.queryCost,dite_eq_right h,lintegral_zero,ENNReal.toReal_zero]
    norm_num

end Stochastic.CategoricalDigits
