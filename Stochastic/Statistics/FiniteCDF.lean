-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.DyadicMass
public import Stochastic.Statistics.FiniteVariation

@[expose] public section

/-! Exact cumulative probabilities from finite integer cells. Decoder fibers are counted by equivalences, without enumerating their entropy domains. -/

namespace Stochastic.FiniteCDF

open scoped BigOperators ENNReal

theorem uniform_event (n : Nat) (hn : 0 < n) (s : Set (Fin n)) :
    (uniformLaw n hn).toOuterMeasure s =
      (Nat.card {i : Fin n // i ∈ s} : ENNReal)/n := by
  classical
  rw [Nat.card_eq_fintype_card]
  rw [PMF.toOuterMeasure_apply,tsum_fintype]
  have hs : (∑ i : Fin n, s.indicator (uniformLaw n hn) i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ s), (n : ENNReal)⁻¹ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp only [Set.indicator_of_mem hi,hi,↓reduceIte,uniformLaw_apply]
    · simp only [Set.indicator_of_notMem hi,hi,↓reduceIte]
  rw [hs]
  simp only [Finset.sum_const,Fintype.card_subtype,nsmul_eq_mul,div_eq_mul_inv]

theorem uniform_map_event {α : Type*} (n : Nat) (hn : 0 < n)
    (f : Fin n → α) (s : Set α) :
    ((uniformLaw n hn).map f).toOuterMeasure s =
      (Nat.card {i : Fin n // f i ∈ s} : ENNReal)/n := by
  rw [PMF.toOuterMeasure_map_apply,uniform_event]
  rfl

def prefixEquiv (n k : Nat) (hk : k ≤ n) :
    {i : Fin n // i.val < k} ≃ Fin k where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans_le hk⟩,i.isLt⟩
  left_inv i := by apply Subtype.ext; apply Fin.ext; rfl
  right_inv i := by apply Fin.ext; rfl

theorem uniform_prefix (n : Nat) (hn : 0 < n) (k : Nat) :
    (uniformLaw n hn).toOuterMeasure {i | i.val < k} =
      ((min n k : Nat) : ENNReal)/n := by
  classical
  have he : {i : Fin n | i.val < k} = {i | i.val < min n k} := by
    ext i
    have hi := i.isLt
    simp only [Set.mem_ofPred_eq]
    omega
  rw [he,uniform_event]
  change (Nat.card {i : Fin n // i.val < min n k} : ENNReal)/n = _
  have hc := Nat.card_congr (prefixEquiv n (min n k) (Nat.min_le_left n k))
  have hfin : Nat.card (Fin (min n k)) = min n k := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [hfin] at hc
  rw [hc]

theorem native_prefix (partition : DyadicCells.Partition) (k : Nat)
    (hk : k ≤ partition.cells) (ticket : Fin partition.total) :
    (partition.native ticket).val < k ↔ ticket.val < partition.cut k := by
  have hcell := partition.native_cell ticket
  constructor
  · intro h
    exact hcell.2.trans_le (partition.cut_le (by omega) hk)
  · intro h
    by_contra hn
    have hcut := partition.cut_le (by omega : k ≤ (partition.native ticket).val)
      (partition.native ticket).isLt.le
    omega

theorem partition_prefix (partition : DyadicCells.Partition) (k : Nat)
    (hk : k ≤ partition.cells) :
    ((uniformLaw partition.total partition.total_positive).map partition.native).toOuterMeasure
      {i | i.val < k} = (partition.cut k : ENNReal)/partition.total := by
  rw [PMF.toOuterMeasure_map_apply]
  have he : partition.native ⁻¹' {i | i.val < k} = {ticket | ticket.val < partition.cut k} := by
    ext ticket
    exact native_prefix partition k hk ticket
  rw [he,uniform_prefix,Nat.min_eq_right (partition.cut_bounds k hk)]

theorem ordered_prefix {α β : Type*} [Fintype α] [LinearOrder α] [Preorder β]
    (f : α → β) (hf : Monotone f) (x : β) (hnonempty : ∃ a, f a ≤ x) :
    ∃ a, {i | f i ≤ x} = {i | i ≤ a} := by
  classical
  let sites := (Finset.univ : Finset α).filter (fun i => f i ≤ x)
  have hs : sites.Nonempty := by
    obtain ⟨a,ha⟩ := hnonempty
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩⟩
  let a := sites.max' hs
  have ha : f a ≤ x := (Finset.mem_filter.mp (Finset.max'_mem sites hs)).2
  refine ⟨a,?_⟩
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hi
    exact Finset.le_max' sites i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
  · intro hi
    exact (hf hi).trans ha

end Stochastic.FiniteCDF
