-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticGauss
public import Stochastic.Research.FiniteFejerFourier
public import Stochastic.Research.AffineQuadratic
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod MulChar AddChar
open scoped BigOperators

variable (p : Nat) [Fact p.Prime]

theorem character_sum (odd : p ≠ 2) : (∑ x : ZMod p, character p x) = 0 :=
  MulChar.sum_eq_zero_of_ne_one (character_nontrivial p odd)

theorem character_dft (odd : p ≠ 2) (t : ZMod p) :
    ZMod.dft (character p) t = character p (-t) * gauss p := by
  by_cases zero : t = 0
  · subst t
    rw [ZMod.dft_apply_zero, character_sum p odd]
    simp only [neg_zero, character_apply, quadraticChar_zero, Int.cast_zero, zero_mul]
  · let u : (ZMod p)ˣ := Units.mk0 (-t) (neg_ne_zero.mpr zero)
    have shifted := gaussSum_mulShift_eq (character p) stdAddChar u
    rw [(character_quadratic p).inv] at shifted
    change gaussSum (character p) (stdAddChar.mulShift (-t)) =
      character p (-t) * gauss p at shifted
    rw [← shifted]
    rw [ZMod.dft_apply]
    unfold gaussSum
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_eq_mul, AddChar.mulShift_apply, neg_mul, mul_comm t j]
    exact mul_comm _ _

noncomputable def spectrum (t : ZMod p) : ℂ :=
  if t = 0 then 0 else character p (-t) * gauss p / (stdAddChar t - 1)

noncomputable def potential : ZMod p → ℂ := ZMod.dft.symm (spectrum p)

theorem character_ne_one {t : ZMod p} (nonzero : t ≠ 0) : stdAddChar t ≠ 1 := by
  intro equal
  have at_zero : (stdAddChar (0 : ZMod p) : ℂ) = 1 := map_zero_eq_one _
  apply nonzero
  exact injective_stdAddChar (equal.trans at_zero.symm)

theorem spectrum_difference (odd : p ≠ 2) (t : ZMod p) :
    (stdAddChar t - 1) * spectrum p t = ZMod.dft (character p) t := by
  rw [character_dft p odd]
  by_cases zero : t = 0
  · subst t
    simp only [spectrum, ite_true, mul_zero, neg_zero, character_apply, quadraticChar_zero,
      Int.cast_zero, zero_mul]
  · rw [spectrum, ite_eq_right zero]
    field_simp [sub_ne_zero.mpr (character_ne_one p zero)]

theorem potential_fourier : ZMod.dft (potential p) = spectrum p :=
  ZMod.dft.apply_symm_apply (spectrum p)

theorem potential_sum : (∑ x : ZMod p, potential p x) = 0 := by
  rw [← ZMod.dft_apply_zero, potential_fourier]
  simp only [spectrum, ite_true]

theorem potential_expansion (x : ZMod p) :
    potential p x = (p : ℂ)⁻¹ * ∑ t : ZMod p, stdAddChar (t * x) * spectrum p t := by
  unfold potential
  rw [ZMod.invDFT_apply]
  simp only [smul_eq_mul]

/-- The finite Fourier potential is an exact cyclic antiderivative of the
quadratic character. No convergence or analytic prime-existence hypothesis is used. -/
theorem potential_step (odd : p ≠ 2) (x : ZMod p) :
    potential p (x + 1) - potential p x = character p x := by
  rw [potential_expansion, potential_expansion, ← mul_sub, ← Finset.sum_sub_distrib]
  have each (t : ZMod p) :
      stdAddChar (t * (x + 1)) * spectrum p t - stdAddChar (t * x) * spectrum p t =
        stdAddChar (t * x) * ZMod.dft (character p) t := by
    rw [mul_add, mul_one, map_add_eq_mul, ← spectrum_difference p odd t]
    ring
  rw [Finset.sum_congr rfl (fun t _ => each t)]
  have inversion := congrFun (ZMod.dft.symm_apply_apply (character p)) x
  rw [ZMod.invDFT_apply] at inversion
  simpa only [smul_eq_mul] using inversion

end Stochastic.AffineQuadraticGauss
