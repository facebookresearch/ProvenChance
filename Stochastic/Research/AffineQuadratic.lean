-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.AffineQuadraticSeed
@[expose] public section
namespace Stochastic.AffineQuadraticCharacter
open CyclicMax RademacherMenshov
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

noncomputable def cyclicMaximalSquare (offset : Nat) : ℝ :=
  (Finset.range (p+1)).sup' (by simp) (fun k => (blockSum (path p) offset k)^2)

noncomputable def cyclicAverage : ℝ :=
  (∑ b : ZMod p,cyclicMaximalSquare p b.val)/(p : ℝ)

theorem affine_maximal_exact (odd : p≠2) {a : ZMod p} (nonzero : a≠0) (b : ZMod p) :
    maximalSquare (affine p a b) p=cyclicMaximalSquare p (b/a).val/4 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k member
    rw [affine_prefix_square p odd nonzero b k]
    exact div_le_div_of_nonneg_right (Finset.le_sup'
      (fun k => (blockSum (path p) (b/a).val k)^2) member) (by norm_num)
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ)<4)).mpr
    apply Finset.sup'_le
    intro k member
    have bound := prefix_square_le_maximal (affine p a b) p k
      (by have := Finset.mem_range.mp member; omega)
    rw [affine_prefix_square p odd nonzero b k] at bound
    linarith

theorem affine_zero_prefix (odd : p≠2) (b : ZMod p) (k : Nat) :
    prefixSum (affine p 0 b) k=(k : ℝ)*character p b/2 := by
  unfold prefixSum blockSum affine
  simp only [zero_mul,zero_add,mean_eq p odd,data,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- The zero-slope seed is retained exactly, including its full-period maximum. -/
theorem affine_zero_maximal (odd : p≠2) (b : ZMod p) :
    maximalSquare (affine p 0 b) p=(p : ℝ)^2*(character p b)^2/4 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k member
    rw [affine_zero_prefix p odd b k,div_pow,mul_pow]
    have count : k≤p := by have := Finset.mem_range.mp member; omega
    have squares : (k : ℝ)^2≤(p : ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left count 2
    have bound := mul_le_mul_of_nonneg_right squares (sq_nonneg (character p b))
    norm_num only at ⊢
    linarith
  · have bound := prefix_square_le_maximal (affine p 0 b) p p (Nat.le_refl p)
    rw [affine_zero_prefix p odd b p,div_pow,mul_pow] at bound
    norm_num only at bound
    exact bound

theorem affine_nonzero_sum (odd : p≠2) {a : ZMod p} (nonzero : a≠0) :
    (∑ b : ZMod p,maximalSquare (affine p a b) p)=
      (∑ b : ZMod p,cyclicMaximalSquare p b.val)/4 := by
  rw [Finset.sum_congr rfl (fun b _ => affine_maximal_exact p odd nonzero b),← Finset.sum_div]
  congr 1
  let e := Equiv.mulRight₀ a⁻¹ (inv_ne_zero nonzero)
  exact Equiv.sum_comp e (fun b : ZMod p => cyclicMaximalSquare p b.val)

theorem affine_zero_sum (odd : p≠2) :
    (∑ b : ZMod p,maximalSquare (affine p 0 b) p)=
      (p : ℝ)^2*((p : ℝ)-1)/4 := by
  rw [Finset.sum_congr rfl (fun b _ => affine_zero_maximal p odd b),← Finset.sum_div,
    ← Finset.mul_sum,character_square_sum]

/-- Exact complete-seed expectation: the zero-slope contribution is the baseline
population-variance term, and nonzero slopes yield the uniform cyclic maximum. -/
theorem seed_average_exact (odd : p≠2) :
    seedAverage p=((p : ℝ)-1)/4+((p : ℝ)-1)/(4*(p : ℝ))*cyclicAverage p := by
  let nonzeroSum := (∑ b : ZMod p,cyclicMaximalSquare p b.val)/4
  let zeroSum := (p : ℝ)^2*((p : ℝ)-1)/4
  have each (a : ZMod p) : (∑ b : ZMod p,maximalSquare (affine p a b) p)=
      nonzeroSum+(if a=0 then zeroSum-nonzeroSum else 0) := by
    by_cases zero : a=0
    · subst a
      rw [affine_zero_sum p odd]
      simp only [ite_true]
      change zeroSum=nonzeroSum+(zeroSum-nonzeroSum)
      ring
    · rw [affine_nonzero_sum p odd zero]
      simp only [ite_eq_right zero,add_zero]
      rfl
  have total : (∑ a : ZMod p,∑ b : ZMod p,maximalSquare (affine p a b) p)=
      ((p : ℝ)-1)*nonzeroSum+zeroSum := by
    rw [Finset.sum_congr rfl (fun a _ => each a)]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  unfold seedAverage
  rw [total]
  unfold nonzeroSum zeroSum cyclicAverage
  have nonzero : (p : ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp
  ring

theorem seed_program_expect_exact (odd : p≠2) :
    (PairwiseGenerator.seedProgram (p := p)).expect
      (fun seed => maximalSquare (observation p seed) p)=
        ((p : ℝ)-1)/4+((p : ℝ)-1)/(4*(p : ℝ))*cyclicAverage p := by
  rw [seed_program_expect,seed_average_exact p odd]

/-- This exact ratio reduces a universal affine maximal inequality to a
uniform bound on the mean cyclic character maximum; no prime-existence result
is imported as an assumption or introduced as an axiom. -/
theorem normalized_seed_maximal (odd : p≠2) :
    seedAverage p/((p : ℝ)*variance p)=1+cyclicAverage p/(p : ℝ) := by
  rw [seed_average_exact p odd,variance_eq p odd]
  have positive : 0<(p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have count : (2 : ℝ)≤(p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have nonzero : (p : ℝ)≠0 := ne_of_gt positive
  have minus_nonzero : (p : ℝ)-1≠0 := by linarith
  field_simp

end Stochastic.AffineQuadraticCharacter
