-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticPrefixUnbounded
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod
variable (p : Nat) [Fact p.Prime]

theorem normalized_prefix_lower (odd : p ≠ 2) (k : Nat) (bound : k ≤ p) :
    (CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k)^2 / (4 * (p : ℝ)) ≤
      AffineQuadraticCharacter.seedAverage p /
        ((p : ℝ) * AffineQuadraticCharacter.variance p) := by
  have p_positive : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have p_large : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have variance_positive : 0 < (p : ℝ) * AffineQuadraticCharacter.variance p := by
    rw [AffineQuadraticCharacter.variance_eq p odd]
    positivity
  have lower := AffineQuadraticCharacter.seed_average_lower p odd k bound
  have divided := div_le_div_of_nonneg_right lower variance_positive.le
  convert divided using 1
  rw [AffineQuadraticCharacter.variance_eq p odd]
  field_simp
  ring

omit [Fact p.Prime] in
/-- No universal constant bounds the expected affine quadratic-character
prefix maximum by sample count times population variance. The full two-digit
uniform seed law includes the zero slope. Every prime and large prefix is
constructed from proved finite identities and Dirichlet's theorem. -/
theorem unbounded_normalized_affine_maximal (C : ℝ) (threshold : Nat) :
    ∃ (p : Nat) (prime : p.Prime), threshold < p ∧ p % 8 = 7 ∧
      (letI : Fact p.Prime := ⟨prime⟩
       C < AffineQuadraticCharacter.seedAverage p /
         ((p : ℝ) * AffineQuadraticCharacter.variance p)) := by
  let B : ℝ := max C 0 + 1
  have B_positive : 0 < B := by dsimp [B]; linarith [le_max_right C 0]
  have C_bound : C < B := by dsimp [B]; linarith [le_max_left C 0]
  obtain ⟨p, prime, large, residue, k, bound, prefix_large⟩ :=
    exists_large_character_prefix (2 * Real.sqrt B) threshold
  let : Fact p.Prime := ⟨prime⟩
  have p_positive : (0 : ℝ) < p := by exact_mod_cast prime.pos
  have scaled_square : (2 * Real.sqrt B * Real.sqrt p)^2 = 4 * B * (p : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt B_positive.le, Real.sq_sqrt p_positive.le]
    ring
  have squared := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt B * Real.sqrt p)
    (abs_nonneg (CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k))).mpr prefix_large
  rw [scaled_square, sq_abs] at squared
  have ratio_large : B <
      (CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k)^2 / (4 * (p : ℝ)) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * p)).mpr
    nlinarith
  refine ⟨p, prime, large, residue, ?_⟩
  exact (C_bound.trans ratio_large).trans_le (normalized_prefix_lower p (by omega) k bound)

/-- The same counterexample is stated directly for the randomized program's
expectation, rather than only for an algebraic seed average. -/
theorem unbounded_program_affine_maximal (C : ℝ) (threshold : Nat) :
    ∃ (p : Nat) (prime : p.Prime), threshold < p ∧ p % 8 = 7 ∧
      (letI : Fact p.Prime := ⟨prime⟩
       C < (PairwiseGenerator.seedProgram (p := p)).expect
         (fun seed => AffineQuadraticCharacter.maximalSquare
           (AffineQuadraticCharacter.observation p seed) p) /
             ((p : ℝ) * AffineQuadraticCharacter.variance p)) := by
  obtain ⟨p, prime, large, residue, bound⟩ := unbounded_normalized_affine_maximal C threshold
  let : Fact p.Prime := ⟨prime⟩
  refine ⟨p, prime, large, residue, ?_⟩
  rw [AffineQuadraticCharacter.seed_program_expect]
  exact bound

end Stochastic.AffineQuadraticGauss
