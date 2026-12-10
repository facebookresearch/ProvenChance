-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.AffineQuadraticMaximal
public import Stochastic.Randomness.Pairwise
public import Stochastic.Expectation
@[expose] public section

namespace Stochastic.AffineQuadraticCharacter
open CyclicMax MeasureTheory
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

/-- The actual affine counter indexes the character-derived finite data set.
The same counter conversion is used at every natural-number time. -/
noncomputable def observation (seed : Fin p × Fin p) (j : Nat) : ℝ :=
  data p (ZMod.finEquiv p (PairwiseGenerator.index seed ((ZMod.finEquiv p).symm (j : ZMod p))))-mean p

theorem observation_eq (seed : Fin p × Fin p) :
    observation p seed=affine p (ZMod.finEquiv p seed.1) (ZMod.finEquiv p seed.2) := by
  funext j
  simp only [observation,PairwiseGenerator.index,affine,RingEquiv.apply_symm_apply]

/-- The complete two-digit uniform seed program has exactly the finite affine
average. No zero-slope or low-probability seed is discarded. -/
theorem seed_program_expect :
    (PairwiseGenerator.seedProgram (p := p)).expect
      (fun seed => maximalSquare (observation p seed) p)=seedAverage p := by
  let e := (ZMod.finEquiv p).toEquiv
  have inner (a : Fin p) :
      (∑ b : Fin p,maximalSquare (affine p (e a) (e b)) p)=
        ∑ b : ZMod p,maximalSquare (affine p (e a) b) p :=
    e.sum_comp (fun b => maximalSquare (affine p (e a) b) p)
  have both : (∑ a : Fin p,∑ b : Fin p,maximalSquare (affine p (e a) (e b)) p)=
      ∑ a : ZMod p,∑ b : ZMod p,maximalSquare (affine p a b) p := by
    rw [Finset.sum_congr rfl (fun a _ => inner a)]
    exact e.sum_comp (fun a => ∑ b : ZMod p,maximalSquare (affine p a b) p)
  simp only [PairwiseGenerator.seedProgram,Program.pair,Program.joint,Program.expect_bind,Program.expect_map,
    Program.expect_uniform,smul_eq_mul,observation_eq]
  rw [← Finset.mul_sum]
  change (p : ℝ)⁻¹*((p : ℝ)⁻¹*(∑ a : Fin p,∑ b : Fin p,maximalSquare (affine p (e a) (e b)) p))=seedAverage p
  rw [both]
  unfold seedAverage
  ring

theorem seed_program_integral :
    (∫ seed,maximalSquare (observation p seed) p ∂PairwiseGenerator.seedLaw (p := p))=seedAverage p := by
  exact ((PairwiseGenerator.seedProgram (p := p)).expect_eq_integral
    (fun seed => maximalSquare (observation p seed) p)).symm.trans (seed_program_expect p)

theorem seed_program_maximal_lower (odd : p≠2) (t : Nat) (bound : t≤p) :
    ((p : ℝ)-1)/(p : ℝ)*(prefixSum (path p) t)^2/16≤
      (PairwiseGenerator.seedProgram (p := p)).expect
        (fun seed => maximalSquare (observation p seed) p) := by
  rw [seed_program_expect]
  exact seed_average_lower p odd t bound

/-- A putative log-free affine maximal constant forces a uniform square-root
bound on every prime quadratic-character prefix. Combined with an independently
proved number-theoretic lower bound, this is the complete probabilistic reduction. -/
theorem affine_constant_forces_character_bound (odd : p≠2) (constant : ℝ)
    (maximal_bound : (PairwiseGenerator.seedProgram (p := p)).expect
      (fun seed => maximalSquare (observation p seed) p)≤constant*(p : ℝ)*variance p)
    (t : Nat) (bound : t≤p) :
    (prefixSum (path p) t)^2≤4*constant*(p : ℝ) := by
  have lower := seed_program_maximal_lower p odd t bound
  have combined := lower.trans maximal_bound
  rw [variance_eq p odd] at combined
  have positive : 0<(p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have nonzero : (p : ℝ)≠0 := ne_of_gt positive
  have count : (2 : ℝ)≤(p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have count_minus : 0<(p : ℝ)-1 := by linarith
  have multiplied := mul_le_mul_of_nonneg_right combined
    (le_of_lt (mul_pos (by norm_num : (0 : ℝ)<16) positive))
  have left : (((p : ℝ)-1)/(p : ℝ)*(prefixSum (path p) t)^2/16)*(16*(p : ℝ))=
      ((p : ℝ)-1)*(prefixSum (path p) t)^2 := by
    field_simp
  have right : (constant*(p : ℝ)*(((p : ℝ)-1)/(4*(p : ℝ))))*(16*(p : ℝ))=
      ((p : ℝ)-1)*(4*constant*(p : ℝ)) := by
    field_simp
    ring
  rw [left,right] at multiplied
  exact le_of_mul_le_mul_left multiplied count_minus

end Stochastic.AffineQuadraticCharacter
