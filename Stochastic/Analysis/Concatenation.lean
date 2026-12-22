-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Lean.Elab.Tactic.Omega
@[expose] public section

namespace Stochastic.Concatenation
open scoped BigOperators

def start (length : Nat → Nat) (k : Nat) : Nat := ∑ i ∈ Finset.range k, length i

def encode (length : Nat → Nat) (site : Sigma (fun k => Fin (length k))) : Nat :=
  start length site.1 + site.2.val

theorem start_succ (length : Nat → Nat) (k : Nat) :
    start length (k+1) = start length k + length k := Finset.sum_range_succ _ _

theorem start_strict (length : Nat → Nat) (positive : ∀ k, 0 < length k) :
    StrictMono (start length) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [start_succ]
  exact Nat.lt_add_of_pos_right (positive k)

theorem start_lower (length : Nat → Nat) (positive : ∀ k, 0 < length k) (k : Nat) :
    k ≤ start length k := by
  calc
    k = ∑ _i ∈ Finset.range k, (1 : Nat) := by simp
    _ ≤ start length k := Finset.sum_le_sum (fun i _ => positive i)

theorem encode_injective (length : Nat → Nat) (positive : ∀ k, 0 < length k) :
    Function.Injective (encode length) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ equal
  change start length k + i.val = start length l + j.val at equal
  by_cases same : k = l
  · subst l
    have indices : i = j := Fin.ext (Nat.add_left_cancel equal)
    exact congrArg (Sigma.mk k) indices
  · rcases lt_or_gt_of_ne same with before | after
    · have disjoint := (start_strict length positive).monotone (Nat.succ_le_of_lt before)
      rw [start_succ] at disjoint
      have bounded := i.isLt
      omega
    · have disjoint := (start_strict length positive).monotone (Nat.succ_le_of_lt after)
      rw [start_succ] at disjoint
      have bounded := j.isLt
      omega

theorem exists_level (length : Nat → Nat) (positive : ∀ k, 0 < length k) (n : Nat) :
    ∃ k, n < start length (k+1) := by
  refine ⟨n, ?_⟩
  have lower := start_lower length positive (n+1)
  omega

/-- The least enclosing block is computed by a terminating natural-number
search. No choice-based inverse or bounded-horizon surrogate is used. -/
def level (length : Nat → Nat) (positive : ∀ k, 0 < length k) (n : Nat) : Nat :=
  Nat.find (exists_level length positive n)

theorem level_upper (length : Nat → Nat) (positive : ∀ k, 0 < length k) (n : Nat) :
    n < start length (level length positive n + 1) := Nat.find_spec (exists_level length positive n)

theorem level_lower (length : Nat → Nat) (positive : ∀ k, 0 < length k) (n : Nat) :
    start length (level length positive n) ≤ n := by
  by_cases zero : level length positive n = 0
  · simp [zero, start]
  · obtain ⟨k, equal⟩ := Nat.exists_eq_succ_of_ne_zero zero
    have minimal : ¬n < start length (k+1) :=
      Nat.find_min (exists_level length positive n) (by change k < level length positive n; omega)
    rw [equal]
    simpa only [Nat.succ_eq_add_one] using Nat.le_of_not_gt minimal

def decode (length : Nat → Nat) (positive : ∀ k, 0 < length k) (n : Nat) :
    Sigma (fun k => Fin (length k)) :=
  ⟨level length positive n, ⟨n - start length (level length positive n), by
    have upper := level_upper length positive n
    rw [start_succ] at upper
    have lower := level_lower length positive n
    omega⟩⟩

theorem encode_decode (length : Nat → Nat) (positive : ∀ k, 0 < length k) (n : Nat) :
    encode length (decode length positive n) = n := by
  have lower := level_lower length positive n
  change start length (level length positive n) + (n - start length (level length positive n)) = n
  omega

theorem decode_encode (length : Nat → Nat) (positive : ∀ k, 0 < length k)
    (site : Sigma (fun k => Fin (length k))) :
    decode length positive (encode length site) = site :=
  encode_injective length positive (encode_decode length positive _)

/-- A computable bijection from consecutive finite blocks onto all natural
times. Every output occurs exactly once. -/
def equiv (length : Nat → Nat) (positive : ∀ k, 0 < length k) :
    Sigma (fun k => Fin (length k)) ≃ Nat where
  toFun := encode length
  invFun := decode length positive
  left_inv := decode_encode length positive
  right_inv := encode_decode length positive

theorem decode_block (length : Nat → Nat) (positive : ∀ k, 0 < length k)
    (k : Nat) (i : Fin (length k)) :
    decode length positive (start length k + i.val) = ⟨k, i⟩ :=
  decode_encode length positive ⟨k, i⟩

def prefixSum {M : Type*} [AddCommMonoid M] (length : Nat → Nat)
    (positive : ∀ k, 0 < length k) (f : Sigma (fun k => Fin (length k)) → M) (n : Nat) : M :=
  ∑ i ∈ Finset.range n, f (decode length positive i)

theorem partial_at_start {M : Type*} [AddCommMonoid M] (length : Nat → Nat)
    (positive : ∀ k, 0 < length k) (f : Sigma (fun k => Fin (length k)) → M) (k : Nat) :
    prefixSum length positive f (start length k) =
      ∑ j ∈ Finset.range k, ∑ i : Fin (length j), f ⟨j, i⟩ := by
  induction k with
  | zero => simp [prefixSum, start]
  | succ k ih =>
      have block : (∑ i ∈ Finset.range (length k),
          f (decode length positive (start length k + i))) =
            ∑ i : Fin (length k), f ⟨k, i⟩ := by
        rw [Finset.sum_range]
        apply Finset.sum_congr rfl
        intro i _
        rw [decode_block]
      rw [start_succ, prefixSum, Finset.sum_range_add, block]
      change prefixSum length positive f (start length k) + _ = _
      rw [ih, Finset.sum_range_succ]

end Stochastic.Concatenation
