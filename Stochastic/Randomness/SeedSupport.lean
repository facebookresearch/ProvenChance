-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.EntropyVector
@[expose] public section

namespace Stochastic.SeedSupport
open MeasureTheory
open scoped ENNReal BigOperators

/-- A deterministic expansion lies in the image of its seed space with
probability one, for every seed distribution. -/
theorem image_probability {S W : Nat} (seeds : PMF (Fin S))
    (expand : Fin S → EntropyVector.Words W) :
    (seeds.map expand).toOuterMeasure (Set.range expand) = 1 := by
  rw [PMF.toOuterMeasure_map_apply]
  have preimage : expand ⁻¹' Set.range expand = Set.univ := by
    ext seed
    simp
  rw [preimage]
  simpa using seeds.tsum_coe

/-- The uniform reference places at most `S` times one word-vector atom
on the image of an `S`-element seed space. Collisions only decrease this mass. -/
theorem uniform_image_bound {S W : Nat} (expand : Fin S → EntropyVector.Words W) :
    (EntropyVector.seedProgram W).law.toOuterMeasure (Set.range expand) ≤
      (S : ENNReal) * ((UInt64.size : ENNReal)⁻¹)^W := by
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure]
  have image : Set.range expand = ⋃ seed, {expand seed} := by
    ext words
    simp
  rw [image]
  have mass (seed : Fin S) :
      (EntropyVector.seedProgram W).law.toMeasure {expand seed} =
        ((UInt64.size : ENNReal)⁻¹)^W := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      EntropyVector.seed_mass]
  calc
    _ ≤ ∑' seed : Fin S, (EntropyVector.seedProgram W).law.toMeasure {expand seed} :=
      measure_iUnion_le _
    _ = _ := by
      simp only [mass, tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Any all-event statistical source certificate for a short deterministic
seed must pay the full support obstruction. This is separate from bounded
computational indistinguishability and cannot be repaired by uniform marginals. -/
theorem domination_obstruction {S W : Nat} (seeds : PMF (Fin S))
    (expand : Fin S → EntropyVector.Words W) (scale slack : ENNReal)
    (certificate : LawApproximation (seeds.map expand)
      (EntropyVector.seedProgram W).law scale slack) :
    1 ≤ scale * ((S : ENNReal) * ((UInt64.size : ENNReal)⁻¹)^W) + slack := by
  have bound := certificate.event_bound (Set.range expand)
  rw [image_probability] at bound
  exact bound.trans (add_le_add_left (mul_le_mul_right (uniform_image_bound expand) scale) slack)

end Stochastic.SeedSupport
