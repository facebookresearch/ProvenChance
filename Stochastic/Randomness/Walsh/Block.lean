-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Stochastic.WalshBlock
open scoped BigOperators

abbrev Bits (k : Nat) := Fin k → Bool
abbrev Seed (k : Nat) := Bool × Bits k

def sign (bit : Bool) : ℤ := if bit then -1 else 1

def character {k : Nat} (address seed : Bits k) : ℤ :=
  ∏ i, sign (address i && seed i)

/-- The common independent sign makes every odd joint moment vanish.
The character address family has exactly `2^k` outputs. -/
def value {k : Nat} (address : Bits k) (seed : Seed k) : ℤ :=
  sign seed.1 * character address seed.2

theorem bool_sum (f : Bool → ℤ) : (∑ bit, f bit) = f false + f true := by
  have univ_eq : (Finset.univ : Finset Bool) = {false, true} := by
    ext bit
    cases bit <;> simp
  rw [univ_eq, Finset.sum_pair (by decide : false ≠ true)]

theorem sign_square (bit : Bool) : sign bit * sign bit = 1 := by
  cases bit <;> decide

theorem character_zero {k : Nat} (seed : Bits k) :
    character (fun _ => false) seed = 1 := by
  simp [character, sign]

theorem character_comm {k : Nat} (address seed : Bits k) :
    character address seed = character seed address := by
  unfold character
  apply Finset.prod_congr rfl
  intro i _
  rw [Bool.and_comm]

theorem character_mul {k : Nat} (a b seed : Bits k) :
    character a seed * character b seed =
      character (fun i => Bool.xor (a i) (b i)) seed := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases ha : a i <;> cases hb : b i <;> cases seed i <;> simp [ha, hb, sign]

theorem character_square {k : Nat} (address seed : Bits k) :
    character address seed * character address seed = 1 := by
  have zero : (fun i => Bool.xor (address i) (address i)) = (fun _ => false) := by
    funext i
    cases address i <;> rfl
  rw [character_mul, zero, character_zero]

/-- The exact Walsh transform of the constant function. -/
theorem character_sum {k : Nat} (address : Bits k) :
    (∑ seed, character address seed) =
      if address = (fun _ => false) then (2 : ℤ)^k else 0 := by
  classical
  have expansion : (∑ seed, character address seed) =
      ∏ i, ∑ bit : Bool, sign (address i && bit) :=
    (Fintype.prod_sum (fun i : Fin k => fun bit : Bool => sign (address i && bit))).symm
  rw [expansion]
  have coordinate (i : Fin k) : (∑ bit : Bool, sign (address i && bit)) =
      if address i then 0 else 2 := by
    rw [bool_sum]
    cases address i <;> decide
  simp_rw [coordinate]
  split_ifs with zero
  · rw [zero]
    simp
  · obtain ⟨i, nonzero⟩ : ∃ i, address i = true := by
      by_contra absent
      apply zero
      funext i
      cases equation : address i with
      | false => rfl
      | true => exact False.elim (absent ⟨i, equation⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [nonzero])

theorem sum_value {k : Nat} (address : Bits k) :
    (∑ seed : Seed k, value address seed) = 0 := by
  rw [Fintype.sum_prod_type, bool_sum]
  simp [value, sign, Finset.sum_neg_distrib]

theorem value_square {k : Nat} (address : Bits k) (seed : Seed k) :
    value address seed * value address seed = 1 := by
  calc
    _ = (sign seed.1 * sign seed.1) *
        (character address seed.2 * character address seed.2) := by
      unfold value
      ring
    _ = 1 := by rw [sign_square, character_square, one_mul]

theorem value_mul {k : Nat} (a b : Bits k) (seed : Seed k) :
    value a seed * value b seed = character (fun i => Bool.xor (a i) (b i)) seed.2 := by
  calc
    _ = (sign seed.1 * sign seed.1) * (character a seed.2 * character b seed.2) := by
      unfold value
      ring
    _ = _ := by rw [sign_square, one_mul, character_mul]

theorem xor_nonzero {k : Nat} (a b : Bits k) (different : a ≠ b) :
    (fun i => Bool.xor (a i) (b i)) ≠ (fun _ => false) := by
  intro zero
  apply different
  funext i
  have equation := congrFun zero i
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem sum_pair {k : Nat} (a b : Bits k) (different : a ≠ b) :
    (∑ seed : Seed k, value a seed * value b seed) = 0 := by
  have cancel : (∑ seed : Bits k, character (fun i => Bool.xor (a i) (b i)) seed) = 0 := by
    rw [character_sum, ite_eq_right (xor_nonzero a b different)]
  simp_rw [value_mul]
  rw [Fintype.sum_prod_type, bool_sum]
  simp only [cancel, zero_add]

/-- This holds even for repeated addresses; for distinct addresses it is
the remaining third-moment condition for three-wise Rademacher independence. -/
theorem sum_triple {k : Nat} (a b c : Bits k) :
    (∑ seed : Seed k, value a seed * value b seed * value c seed) = 0 := by
  rw [Fintype.sum_prod_type, bool_sum]
  simp [value, sign, Finset.sum_neg_distrib]

/-- A complete block has a rare spike of magnitude `2^k`, and is zero
otherwise. All sums and outputs use the same executable integer definition. -/
theorem block_sum {k : Nat} (seed : Seed k) :
    (∑ address : Bits k, value address seed) =
      sign seed.1 * (if seed.2 = (fun _ => false) then (2 : ℤ)^k else 0) := by
  change (∑ address : Bits k, sign seed.1 * character address seed.2) = _
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ address : Bits k, character address seed.2) =
        ∑ address : Bits k, character seed.2 address := by
      apply Finset.sum_congr rfl
      intro address _
      exact character_comm address seed.2
    _ = _ := character_sum seed.2

end Stochastic.WalshBlock
