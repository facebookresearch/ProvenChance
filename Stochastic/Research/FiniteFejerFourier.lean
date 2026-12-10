-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.FiniteFejer
@[expose] public section

namespace Stochastic.AffineQuadraticFejer
open ZMod AddChar
open scoped BigOperators

variable {p N : Nat} [NeZero p]

noncomputable def frequencyCount (N : Nat) (t : ZMod p) : Nat :=
  ∑ j : Fin N, ∑ k : Fin N,
    if (j.val : ZMod p) - (k.val : ZMod p) = t then 1 else 0

theorem kernel_complex (N : Nat) (x : ZMod p) :
    (kernel N x : ℂ) =
      (∑ j : Fin N, ∑ k : Fin N,
        stdAddChar (x * ((j.val : ZMod p) - (k.val : ZMod p)))) /
          ((N : ℂ) * (p : ℂ)) := by
  unfold kernel
  push_cast
  rw [interval_normSq]

theorem weighted_character (t x : ZMod p) (j k : Fin N) :
    stdAddChar (-(x * t)) * stdAddChar (x * ((j.val : ZMod p) - (k.val : ZMod p))) =
      stdAddChar (x * ((j.val : ZMod p) - (k.val : ZMod p) - t)) := by
  rw [← map_add_eq_mul]
  congr 1
  ring

theorem sum_reorder (f : ZMod p → Fin N → Fin N → ℂ) :
    (∑ x : ZMod p, ∑ j : Fin N, ∑ k : Fin N, f x j k) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ x : ZMod p, f x j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

/-- Every Fourier coefficient is a nonnegative pair count divided by the
interval length. This is an exact finite identity, including cyclic aliases. -/
theorem kernel_fourier {N : Nat} (positive : 0 < N) (t : ZMod p) :
    ZMod.dft (fun x => (kernel N x : ℂ)) t = (frequencyCount N t : ℂ) / (N : ℂ) := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, kernel_complex, ← mul_div_assoc]
  simp_rw [Finset.mul_sum, weighted_character]
  rw [← Finset.sum_div, sum_reorder]
  have each (j k : Fin N) :
      (∑ x : ZMod p,
        stdAddChar (x * ((j.val : ZMod p) - (k.val : ZMod p) - t))) =
          if (j.val : ZMod p) - (k.val : ZMod p) = t then (p : ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar p)]
    simp only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero]
  simp_rw [each]
  have total :
      (∑ j : Fin N, ∑ k : Fin N,
        if (j.val : ZMod p) - (k.val : ZMod p) = t then (p : ℂ) else 0) =
          (p : ℂ) * (frequencyCount N t : ℂ) := by
    unfold frequencyCount
    push_cast
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [total]
  have nonzero : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have N_nonzero : (N : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  field_simp

theorem kernel_fourier_real {N : Nat} (positive : 0 < N) (t : ZMod p) :
    (ZMod.dft (fun x => (kernel N x : ℂ)) t).im = 0 := by
  rw [kernel_fourier positive]
  norm_num

theorem kernel_fourier_nonneg {N : Nat} (positive : 0 < N) (t : ZMod p) :
    0 ≤ (ZMod.dft (fun x => (kernel N x : ℂ)) t).re := by
  rw [kernel_fourier positive]
  norm_num
  positivity

end Stochastic.AffineQuadraticFejer
