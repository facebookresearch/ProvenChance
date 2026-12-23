-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.Walsh.Block
public import Stochastic.Randomness.EntropyBits
@[expose] public section

namespace Stochastic.WalshLevel
open scoped BigOperators
open WalshBlock

def xorBits {k : Nat} (u v : Bits k) : Bits k := fun i => Bool.xor (u i) (v i)

theorem xor_twice {k : Nat} (u v : Bits k) : xorBits (xorBits u v) v = u := by
  funext i
  change Bool.xor (Bool.xor (u i) (v i)) (v i) = u i
  cases u i <;> cases v i <;> decide

def xorEquiv {k : Nat} (v : Bits k) : Bits k ≃ Bits k where
  toFun u := xorBits u v
  invFun u := xorBits u v
  left_inv u := xor_twice u v
  right_inv u := xor_twice u v

theorem xor_zero_iff {k : Nat} (u v : Bits k) :
    xorBits u v = (fun _ => false) ↔ u = v := by
  constructor
  · intro equal
    funext i
    have coordinate := congrFun equal i
    change Bool.xor (u i) (v i) = false at coordinate
    simpa using coordinate
  · intro equal
    subst v
    funext i
    change Bool.xor (u i) (u i) = false
    cases u i <;> rfl

def flip {m : Nat} (r : Fin m) (bits : Fin m → Bool) : Fin m → Bool :=
  fun i => if i = r then !bits i else bits i

theorem flip_twice {m : Nat} (r : Fin m) (bits : Fin m → Bool) : flip r (flip r bits) = bits := by
  funext i
  by_cases equal : i = r
  · subst i
    simp [flip]
  · simp [flip, equal]

def flipEquiv {m : Nat} (r : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := flip r
  invFun := flip r
  left_inv := flip_twice r
  right_inv := flip_twice r

theorem sign_not (bit : Bool) : WalshBlock.sign (!bit) = -WalshBlock.sign bit := by
  cases bit <;> decide

theorem sign_abs (bit : Bool) : |WalshBlock.sign bit| = 1 := by
  cases bit <;> norm_num [WalshBlock.sign]

abbrev Seed (k m : Nat) := Bits k × (Fin m → Bool)
abbrev Site (k m : Nat) := Fin m × Bits k

/-- All blocks share a uniformly shifted Walsh seed. Each block has its
own independent sign. No independence between the shifted seeds is claimed. -/
def value {k m : Nat} (offset : Fin m → Bits k) (site : Site k m) (seed : Seed k m) : ℤ :=
  WalshBlock.value site.2 (seed.2 site.1, xorBits seed.1 (offset site.1))

theorem value_square {k m : Nat} (offset : Fin m → Bits k) (site : Site k m) (seed : Seed k m) :
    value offset site seed * value offset site seed = 1 :=
  WalshBlock.value_square _ _

theorem value_flip {k m : Nat} (offset : Fin m → Bits k) (site : Site k m)
    (u : Bits k) (bits : Fin m → Bool) (r : Fin m) :
    value offset site (u, flip r bits) =
      if site.1 = r then -value offset site (u, bits) else value offset site (u, bits) := by
  by_cases equal : site.1 = r
  · simp [value, WalshBlock.value, flip, equal, sign_not]
  · simp [value, WalshBlock.value, flip, equal]

theorem value_flip_here {k m : Nat} (offset : Fin m → Bits k) (r : Fin m) (a u : Bits k)
    (bits : Fin m → Bool) :
    value offset (r, a) (u, flip r bits) = -value offset (r, a) (u, bits) := by
  rw [value_flip, ite_eq_left rfl]

theorem value_flip_other {k m : Nat} (offset : Fin m → Bits k) (site : Site k m)
    (u : Bits k) (bits : Fin m → Bool) (r : Fin m) (different : site.1 ≠ r) :
    value offset site (u, flip r bits) = value offset site (u, bits) := by
  rw [value_flip, ite_eq_right different]

theorem sum_cancel {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℤ)
    (negate : ∀ x, f (e x) = -f x) : (∑ x, f x) = 0 := by
  have invariant := e.sum_comp f
  simp_rw [negate, Finset.sum_neg_distrib] at invariant
  omega

theorem sum_value {k m : Nat} (offset : Fin m → Bits k) (site : Site k m) :
    (∑ seed : Seed k m, value offset site seed) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro u _
  apply sum_cancel (flipEquiv site.1)
  intro bits
  change value offset site (u, flip site.1 bits) = -value offset site (u, bits)
  rw [value_flip, ite_eq_left rfl]

theorem sum_pair {k m : Nat} (offset : Fin m → Bits k) (x y : Site k m) (different : x ≠ y) :
    (∑ seed : Seed k m, value offset x seed * value offset y seed) = 0 := by
  classical
  rcases x with ⟨r, a⟩
  rcases y with ⟨s, b⟩
  rw [Fintype.sum_prod_type]
  by_cases equal : r = s
  · subst s
    have addresses : a ≠ b := by
      intro same
      subst b
      exact different rfl
    have cancellation :
        (∑ u : Bits k, character (fun i => Bool.xor (a i) (b i)) (xorBits u (offset r))) = 0 := by
      change (∑ u : Bits k, character (fun i => Bool.xor (a i) (b i)) (xorEquiv (offset r) u)) = 0
      rw [(xorEquiv (offset r)).sum_comp, character_sum,
        ite_eq_right (xor_nonzero a b addresses)]
    have inner (u : Bits k) :
        (∑ bits : Fin m → Bool, value offset (r, a) (u, bits) * value offset (r, b) (u, bits)) =
          (Fintype.card (Fin m → Bool) : ℤ) *
            character (fun i => Bool.xor (a i) (b i)) (xorBits u (offset r)) := by
      simp_rw [value, WalshBlock.value_mul]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [inner]
    rw [← Finset.mul_sum, cancellation, mul_zero]
  · apply Finset.sum_eq_zero
    intro u _
    apply sum_cancel (flipEquiv r)
    intro bits
    change value offset (r, a) (u, flip r bits) * value offset (s, b) (u, flip r bits) = _
    rw [value_flip_here, value_flip_other offset (s, b) u bits r (Ne.symm equal)]
    ring

theorem sum_triple {k m : Nat} (offset : Fin m → Bits k) (x y z : Site k m) :
    (∑ seed : Seed k m, value offset x seed * value offset y seed * value offset z seed) = 0 := by
  classical
  rcases x with ⟨r, a⟩
  rcases y with ⟨s, b⟩
  rcases z with ⟨t, c⟩
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro u _
  by_cases first : r = s
  · subst s
    by_cases third : r = t
    · subst t
      apply sum_cancel (flipEquiv r)
      intro bits
      change value offset (r, a) (u, flip r bits) * value offset (r, b) (u, flip r bits) *
        value offset (r, c) (u, flip r bits) = _
      rw [value_flip_here, value_flip_here, value_flip_here]
      ring
    · apply sum_cancel (flipEquiv t)
      intro bits
      change value offset (r, a) (u, flip t bits) * value offset (r, b) (u, flip t bits) *
        value offset (t, c) (u, flip t bits) = _
      rw [value_flip_other offset (r, a) u bits t third,
        value_flip_other offset (r, b) u bits t third, value_flip_here]
      ring
  · by_cases third : r = t
    · subst t
      apply sum_cancel (flipEquiv s)
      intro bits
      change value offset (r, a) (u, flip s bits) * value offset (s, b) (u, flip s bits) *
        value offset (r, c) (u, flip s bits) = _
      rw [value_flip_other offset (r, a) u bits s first,
        value_flip_here, value_flip_other offset (r, c) u bits s first]
      ring
    · apply sum_cancel (flipEquiv r)
      intro bits
      change value offset (r, a) (u, flip r bits) * value offset (s, b) (u, flip r bits) *
        value offset (t, c) (u, flip r bits) = _
      rw [value_flip_here, value_flip_other offset (s, b) u bits r (Ne.symm first),
        value_flip_other offset (t, c) u bits r (Ne.symm third)]
      ring

theorem block_sum {k m : Nat} (offset : Fin m → Bits k) (r : Fin m) (seed : Seed k m) :
    (∑ a : Bits k, value offset (r, a) seed) =
      WalshBlock.sign (seed.2 r) * (if seed.1 = offset r then (2 : ℤ)^k else 0) := by
  classical
  change (∑ a : Bits k, WalshBlock.value a (seed.2 r, xorBits seed.1 (offset r))) = _
  rw [WalshBlock.block_sum]
  simp_rw [xor_zero_iff]

/-- Injective offsets permit at most one nonzero block, so the level's
total absolute sum has exactly the stated spike, irrespective of its signs. -/
theorem total_sum_abs {k m : Nat} (offset : Fin m → Bits k) (distinct : Function.Injective offset)
    (seed : Seed k m) :
    |∑ site : Site k m, value offset site seed| =
      if (∃ r, seed.1 = offset r) then (2 : ℤ)^k else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [block_sum]
  by_cases active : ∃ r, seed.1 = offset r
  · rw [ite_eq_left active]
    obtain ⟨r, accepted⟩ := active
    rw [Finset.sum_eq_single r (fun s _ different => by
      have absent : seed.1 ≠ offset s := by
        intro equal
        exact different (distinct (equal.symm.trans accepted))
      rw [ite_eq_right absent, mul_zero]) (by simp)]
    rw [ite_eq_left accepted, abs_mul, sign_abs, one_mul]
    exact abs_of_nonneg (pow_nonneg (by decide) k)
  · rw [ite_eq_right active]
    have each (r : Fin m) :
        WalshBlock.sign (seed.2 r) * (if seed.1 = offset r then (2 : ℤ)^k else 0) = 0 := by
      have absent : seed.1 ≠ offset r := fun equal => active ⟨r, equal⟩
      rw [ite_eq_right absent, mul_zero]
    simp_rw [each]
    simp

end Stochastic.WalshLevel
