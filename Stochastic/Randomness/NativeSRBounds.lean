-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativeSRVector
public import Stochastic.Numeric.SRMoments

@[expose] public section

/-! Actual native vector error, exact finite-word drift and even-moment
probability bounds, including the normalized bound clipped at one. All
observations refer to the stored Float outputs of the cached counter. -/

namespace Stochastic.SRVector

open MeasureTheory
open scoped BigOperators

theorem Plan.weightedError_cast {W N : Nat} (plan : Plan N) (weights : Fin N → ℚ)
    (source : EntropyVector.Words W) :
    (plan.weightedError weights source : ℝ) =
      SRMoments.error plan.cell plan.point (fun i => (weights i : ℝ)) source := by
  unfold Plan.weightedError SRMoments.error SRMoments.data
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_sub]
  apply Finset.sum_congr rfl
  intro i _
  rw [plan.round_observed]

theorem Plan.drift_cast {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) :
    (plan.drift weights : ℝ) = SRMoments.drift plan.cell (fun i => (weights i : ℝ)) := by
  simp only [Plan.drift,SRMoments.drift,Rat.cast_sum,Rat.cast_mul]

theorem Plan.driftBound_cast {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) :
    (plan.driftBound weights : ℝ) = SRMoments.driftBound plan.cell (fun i => (weights i : ℝ)) := by
  simp only [Plan.driftBound,SRMoments.driftBound,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,
    Rat.cast_abs,Rat.cast_natCast]

theorem Plan.energy_cast {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) :
    (plan.energy weights : ℝ) = ∑ i : Fin N, (weights i : ℝ)^2*((plan.cell i).gap : ℝ)^2 := by
  simp only [Plan.energy,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow]

theorem Plan.momentBound_cast {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) (m : Nat) :
    (plan.momentBound weights m : ℝ) =
      2*(6*(m : ℝ))^m*(∑ i : Fin N, (weights i : ℝ)^2*((plan.cell i).gap : ℝ)^2)^m := by
  simp only [Plan.momentBound,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,plan.energy_cast]

theorem Plan.centered_moment {W N m : Nat} (hm : 0 < m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (plan : Plan N) (weights : Fin N → ℚ) :
    (EntropyVector.seedProgram W).expect
      (fun source => ((plan.weightedError weights source-plan.drift weights : ℚ) : ℝ)^(2*m)) ≤
        (plan.momentBound weights m : ℝ) := by
  simp only [Rat.cast_sub,plan.weightedError_cast,plan.drift_cast,plan.momentBound_cast]
  exact SRMoments.weighted_even_moment hm hmW hbudget plan.cell plan.point
    (Fin.castLE_injective plan.horizon) _

theorem Plan.biased_tail {W N m : Nat} (hm : 0 < m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (plan : Plan N) (weights : Fin N → ℚ)
    (t : ℚ) (ht : 0 < t) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | (t+plan.driftBound weights : ℝ) ≤ |(plan.weightedError weights source : ℝ)|} ≤
        (plan.momentBound weights m/t^(2*m) : ℚ) := by
  simp only [plan.weightedError_cast,plan.driftBound_cast,Rat.cast_div,Rat.cast_pow,
    plan.momentBound_cast]
  exact SRMoments.biased_tail hm hmW hbudget plan.cell plan.point
    (Fin.castLE_injective plan.horizon) _ _ (Rat.cast_pos.mpr ht)

def Plan.tailBound {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) (m : Nat) (t : ℚ) : ℚ :=
  min 1 (plan.momentBound weights m/t^(2*m))

theorem Plan.clipped_tail {W N m : Nat} (hm : 0 < m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (plan : Plan N) (weights : Fin N → ℚ)
    (t : ℚ) (ht : 0 < t) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | (t+plan.driftBound weights : ℝ) ≤ |(plan.weightedError weights source : ℝ)|} ≤
        (plan.tailBound weights m t : ℝ) := by
  have h := plan.biased_tail hm hmW hbudget weights t ht
  have h1 : (EntropyVector.seedProgram W).law.toMeasure.real
      {source | (t+plan.driftBound weights : ℝ) ≤ |(plan.weightedError weights source : ℝ)|} ≤ 1 := by
    calc
      _ ≤ (EntropyVector.seedProgram W).law.toMeasure.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  simpa only [Plan.tailBound,Rat.cast_min,Rat.cast_one] using le_min h1 h

end Stochastic.SRVector
