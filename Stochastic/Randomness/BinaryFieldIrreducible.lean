-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace Stochastic.BinaryField

open Polynomial

/-- The supplied modular squaring chain is a divisibility certificate for
every iterate of the binary Frobenius, up to degree 32. -/
theorem frobenius_remainder (n : Nat) (hn : n ≤ 32) :
    modulus ∣ (X : Polynomial (ZMod 2)) ^ (2^n) - remainder n := by
  induction n with
  | zero => simp only [pow_zero, pow_one, remainder, sub_self, dvd_zero]
  | succ n ih =>
    have hprev := ih (by omega)
    have hstep : modulus ∣ (remainder n)^2 - remainder (n+1) := by
      refine ⟨quotient n, ?_⟩
      rw [squaring_certificate ⟨n, by omega⟩]
      ring
    have h := dvd_add (dvd_mul_of_dvd_left hprev
      ((X : Polynomial (ZMod 2))^(2^n) + remainder n)) hstep
    convert h using 1
    rw [Nat.pow_succ, pow_mul]
    ring

theorem frobenius_32 : modulus ∣ (X : Polynomial (ZMod 2))^(2^32) - X := by
  simpa only [remainder] using frobenius_remainder 32 (by omega)

theorem coprime_frobenius_16 :
    IsCoprime modulus ((X : Polynomial (ZMod 2))^(2^16) - X) := by
  obtain ⟨q, hq⟩ := frobenius_remainder 16 (by omega)
  refine ⟨bezoutLeft - bezoutRight*q, bezoutRight, ?_⟩
  have he : (X : Polynomial (ZMod 2))^(2^16) - X =
      remainder 16 - X + modulus*q := by
    linear_combination hq
  rw [he]
  calc
    (bezoutLeft - bezoutRight*q)*modulus +
        bezoutRight*(remainder 16-X+modulus*q) =
        bezoutLeft*modulus + bezoutRight*(remainder 16-X) := by ring
    _ = 1 := bezout_certificate

/-- Rabin's irreducibility criterion, instantiated with the checked
Frobenius and Bézout certificates. No irreducibility oracle is used. -/
theorem modulus_irreducible : Irreducible modulus := by
  apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
    (by rw [modulus_degree]; omega)).mpr
  have hcard : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard, modulus_degree]
  refine ⟨frobenius_32, ?_⟩
  intro n hn hnne
  have hnle : n ≤ 32 := Nat.le_of_dvd (by omega) hn
  have hproper : ∀ i : Fin 33, (i.val ∣ 32 ∧ i.val ≠ 32) → i.val ∣ 16 := by
    decide
  have hd := hproper ⟨n, by omega⟩ ⟨hn, hnne⟩
  exact coprime_frobenius_16.of_isCoprime_of_dvd_right
    (dvd_pow_pow_sub_self_of_dvd hd)

instance : Fact (Irreducible modulus) := ⟨modulus_irreducible⟩

/-- The abstract field used to certify binary word arithmetic. -/
abbrev Element := AdjoinRoot modulus

instance : CharP Element 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) Element).injective 2

noncomputable def powerBasis : PowerBasis (ZMod 2) Element :=
  AdjoinRoot.powerBasis' modulus_monic

theorem powerBasis_dim : powerBasis.dim = 32 := modulus_degree

end Stochastic.BinaryField
