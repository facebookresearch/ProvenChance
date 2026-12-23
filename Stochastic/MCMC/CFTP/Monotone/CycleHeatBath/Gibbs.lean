-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Monotone.CycleHeatBath
public import Stochastic.MCMC.CFTP.StationaryKernel
@[expose] public section

namespace Stochastic.CFTP.Monotone.CycleHeatBath.Gibbs
open scoped ENNReal BigOperators

theorem next_previous {n : Nat} (positive : 0 < n) (site : Fin n) :
    next positive (previous positive site) = site := by
  apply Fin.ext
  change (((site.val + n - 1) % n) + 1) % n = site.val
  by_cases zero : site.val = 0
  · rw [zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    simp [Nat.sub_add_cancel positive, Nat.mod_self]
  · have rearrange : site.val + n - 1 = (site.val - 1) + n := by omega
    rw [rearrange, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : site.val - 1 < n),
      Nat.sub_add_cancel (by omega : 1 ≤ site.val), Nat.mod_eq_of_lt site.isLt]

theorem next_injective {n : Nat} (positive : 0 < n) : Function.Injective (next positive) :=
  (Finite.injective_iff_surjective).mpr (fun site => ⟨previous positive site, next_previous positive site⟩)

theorem next_ne_self {n : Nat} (size : 1 < n) (positive : 0 < n) (site : Fin n) :
    next positive site ≠ site := by
  intro same
  have coordinate := congrArg Fin.val same
  change (site.val + 1) % n = site.val at coordinate
  by_cases inside : site.val + 1 < n
  · rw [Nat.mod_eq_of_lt inside] at coordinate
    omega
  · have boundary : site.val + 1 = n := by omega
    rw [boundary, Nat.mod_self] at coordinate
    omega

theorem previous_ne_self {n : Nat} (size : 1 < n) (positive : 0 < n) (site : Fin n) :
    previous positive site ≠ site := by
  intro same
  have equal := next_previous positive site
  rw [same] at equal
  exact next_ne_self size positive site equal

theorem next_eq_site_iff {n : Nat} (positive : 0 < n) (site other : Fin n) :
    next positive other = site ↔ other = previous positive site := by
  constructor
  · intro equal
    exact next_injective positive (equal.trans (next_previous positive site).symm)
  · intro equal
    rw [equal, next_previous]

/-- A bond has weight two for agreeing spins and one for disagreeing spins.
The product is exactly the zero-field Ising weight up to a common factor. -/
def bond (left right : Bool) : ℚ := if left = right then 2 else 1

theorem bond_positive (left right : Bool) : 0 < bond left right := by
  unfold bond
  split <;> norm_num

def weight {n : Nat} (positive : 0 < n) (state : Configuration n) : ℚ :=
  ∏ site, bond (state site) (state (next positive site))

theorem weight_positive {n : Nat} (positive : 0 < n) (state : Configuration n) :
    0 < weight positive state :=
  Finset.prod_pos (fun _ _ => bond_positive _ _)

def remainder {n : Nat} (positive : 0 < n) (site : Fin n) (state : Configuration n) : ℚ :=
  ∏ other ∈ (Finset.univ.erase site).erase (previous positive site),
    bond (state other) (state (next positive other))

theorem weight_factor {n : Nat} (size : 1 < n) (positive : 0 < n)
    (site : Fin n) (state : Configuration n) :
    weight positive state = bond (state (previous positive site)) (state site) *
      bond (state site) (state (next positive site)) * remainder positive site state := by
  rw [weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ site)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase site) _
    (Finset.mem_erase.mpr ⟨previous_ne_self size positive site, Finset.mem_univ _⟩)]
  rw [next_previous]
  dsimp only [remainder]
  ring

/-- The two configurations agree everywhere except possibly the chosen site. -/
def sameOutside {n : Nat} (site : Fin n) (left right : Configuration n) : Prop :=
  ∀ other, other ≠ site → left other = right other

theorem remainder_eq {n : Nat} (positive : 0 < n) (site : Fin n)
    (left right : Configuration n) (outside : sameOutside site left right) :
    remainder positive site left = remainder positive site right := by
  apply Finset.prod_congr rfl
  intro other present
  have membership := Finset.mem_erase.mp present
  have different := (Finset.mem_erase.mp membership.2).1
  have nextDifferent : next positive other ≠ site := by
    intro equal
    exact membership.1 ((next_eq_site_iff positive site other).mp equal)
  rw [outside other different, outside _ nextDifferent]

theorem update_eq_iff {n : Nat} (positive : 0 < n) (site : Fin n) (ticket : Fin 30)
    (left right : Configuration n) :
    update positive site ticket left = right ↔
      sameOutside site left right ∧ value positive left site ticket = right site := by
  constructor
  · intro equal
    constructor
    · intro other different
      exact (update_other positive site other ticket different left).symm.trans (congrFun equal other)
    · exact (update_at positive site ticket left).symm.trans (congrFun equal site)
  · rintro ⟨outside, atSite⟩
    funext other
    by_cases same : other = site
    · subst other
      exact (update_at positive site ticket left).trans atSite
    · exact (update_other positive site other ticket same left).trans (outside other same)

theorem value_count (count : Nat) (range : count ≤ 2) (spin : Bool) :
    (∑ ticket : Fin 30, if decide (ticket.val < threshold count) = spin then (1 : ℚ) else 0) =
      if spin then (threshold count : ℚ) else 30 - threshold count := by
  interval_cases count <;> cases spin <;>
    norm_num [threshold, Fin.sum_univ_succ, Fin.card_filter_val_lt,
      Fin.card_filter_univ_succ]

/-- The number of equiprobable tickets carrying one configuration to another. -/
def ticketCount {n : Nat} (positive : 0 < n) (site : Fin n)
    (left right : Configuration n) : ℚ :=
  ∑ ticket : Fin 30, if update positive site ticket left = right then 1 else 0

theorem ticketCount_outside {n : Nat} (positive : 0 < n) (site : Fin n)
    (left right : Configuration n) (outside : sameOutside site left right) :
    ticketCount positive site left right =
      if right site then (threshold (neighbours positive left site) : ℚ)
        else 30 - threshold (neighbours positive left site) := by
  simp only [ticketCount, update_eq_iff, outside, true_and, value]
  exact value_count _ (neighbours_le_two positive left site) (right site)

theorem ticketCount_not_outside {n : Nat} (positive : 0 < n) (site : Fin n)
    (left right : Configuration n) (outside : ¬sameOutside site left right) :
    ticketCount positive site left right = 0 := by
  simp only [ticketCount, update_eq_iff, outside, false_and, ite_false, Finset.sum_const_zero]

theorem local_balance (left right first second : Bool) :
    bond left first * bond first right *
      (if second then (threshold (left.toNat + right.toNat) : ℚ)
        else 30 - threshold (left.toNat + right.toNat)) =
    bond left second * bond second right *
      (if first then (threshold (left.toNat + right.toNat) : ℚ)
        else 30 - threshold (left.toNat + right.toNat)) := by
  cases left <;> cases right <;> cases first <;> cases second <;> norm_num [bond, threshold]

/-- Detailed balance for the implemented 30-ticket heat-bath update. The
proof includes arbitrary pairs of configurations, not just adjacent spins. -/
theorem detailed_balance {n : Nat} (size : 1 < n) (positive : 0 < n) (site : Fin n)
    (left right : Configuration n) :
    weight positive left * ticketCount positive site left right =
      weight positive right * ticketCount positive site right left := by
  by_cases outside : sameOutside site left right
  · have reverse : sameOutside site right left := fun other different => (outside other different).symm
    have prevEqual := outside _ (previous_ne_self size positive site)
    have nextEqual := outside _ (next_ne_self size positive site)
    rw [ticketCount_outside positive site left right outside,
      ticketCount_outside positive site right left reverse,
      weight_factor size positive site left, weight_factor size positive site right,
      ← remainder_eq positive site left right outside, ← prevEqual, ← nextEqual]
    simp only [neighbours, ← prevEqual, ← nextEqual]
    have balance := local_balance (left (previous positive site)) (left (next positive site))
      (left site) (right site)
    calc
      _ = (bond (left (previous positive site)) (left site) *
        bond (left site) (left (next positive site)) *
        (if right site then (threshold ((left (previous positive site)).toNat +
          (left (next positive site)).toNat) : ℚ) else 30 - threshold
          ((left (previous positive site)).toNat + (left (next positive site)).toNat))) *
          remainder positive site left := by ring
      _ = _ := by rw [balance]; ring
  · have reverse : ¬sameOutside site right left := by
      intro same
      exact outside (fun other different => (same other different).symm)
    rw [ticketCount_not_outside positive site left right outside,
      ticketCount_not_outside positive site right left reverse, mul_zero, mul_zero]

theorem ticketCount_sum {n : Nat} (positive : 0 < n) (site : Fin n) (left : Configuration n) :
    (∑ right, ticketCount positive site left right) = 30 := by
  classical
  simp only [ticketCount]
  rw [Finset.sum_comm]
  simp

theorem incoming_at_site {n : Nat} (size : 1 < n) (positive : 0 < n)
    (site : Fin n) (right : Configuration n) :
    (∑ left, weight positive left * ticketCount positive site left right) =
      weight positive right * 30 := by
  simp_rw [detailed_balance size positive site]
  rw [← Finset.mul_sum, ticketCount_sum]

end Stochastic.CFTP.Monotone.CycleHeatBath.Gibbs
