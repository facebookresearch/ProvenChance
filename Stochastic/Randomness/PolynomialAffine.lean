-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.FiniteStitch

@[expose] public section

namespace Stochastic.PolynomialGenerator

open MeasureTheory
open scoped ENNReal BigOperators

variable {p : Nat} [Fact p.Prime]

/-- The degree-one coefficients are intercept then slope. -/
def affineEquiv : (Fin 2 → Fin p) ≃ (Fin p × Fin p) where
  toFun seed := (seed 1, seed 0)
  invFun pair := fun i => if i = 0 then pair.2 else pair.1
  left_inv seed := by
    funext i
    fin_cases i <;> simp
  right_inv pair := by simp

theorem index_affine (seed : Fin 2 → Fin p) (point : Fin p) :
    index seed point = PairwiseGenerator.index (affineEquiv seed) point := by
  simp only [index, PairwiseGenerator.index, affineEquiv, Equiv.coe_fn_mk,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, add_comm]

theorem affine_law : (seedProgram (p := p) 2).law.map affineEquiv =
    (PairwiseGenerator.seedProgram (p := p)).law := by
  ext pair
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [seed_mass, PairwiseGenerator.seed_mass, pow_two]

theorem affine_measure : (seedLaw (p := p) 2).map affineEquiv = PairwiseGenerator.seedLaw := by
  rw [seedLaw, PMF.toMeasure_map _ _ (Measurable.of_discrete), affine_law]
  rfl

theorem centered_affine (data : Fin p → ℝ) (i : Nat) (seed : Fin 2 → Fin p) :
    centeredObservation data i seed = PairwiseGenerator.centeredObservation data i (affineEquiv seed) := by
  simp only [centeredObservation, PairwiseGenerator.centeredObservation, index_affine]

theorem pairwise_stitched_bound (data : Fin p → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (J D : Nat) (hD : 0 < D) :
    (seedLaw 2).real {seed | ∃ n : Nat, 0 < n ∧ n < 2^J ∧
      (FiniteStitch.threshold .pairwise R D n.log2 : ℝ) ≤ |RademacherMenshov.blockSum
        (fun i => centeredObservation (k := 2) data i seed) 0 n|} ≤ (J : ℝ)/D := by
  have h := FiniteStitch.pairwise_stitched_bound data R hR hdata J D hD
  let event : Set (Fin p × Fin p) := {seed | ∃ n : Nat,
    0 < n ∧ n < 2^J ∧ (FiniteStitch.threshold .pairwise R D n.log2 : ℝ) ≤
      |RademacherMenshov.blockSum (fun i => PairwiseGenerator.centeredObservation data i seed) 0 n|}
  have he := congrArg (fun law : Measure (Fin p × Fin p) => law.real event)
    (affine_measure (p := p))
  have hm := Measure.map_apply (μ := seedLaw (p := p) 2)
    (Measurable.of_discrete (f := affineEquiv)) (show MeasurableSet event from MeasurableSet.of_discrete)
  simp only [Measure.real, hm] at he
  change (PairwiseGenerator.seedLaw event).toReal ≤ _ at h
  rw [← he] at h
  simpa only [event, Set.preimage_ofPred_eq, centered_affine, Measure.real] using h

end Stochastic.PolynomialGenerator
