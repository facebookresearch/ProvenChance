-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Source
public import Stochastic.Randomness.TotalVariation
@[expose] public section
namespace Stochastic.GumbelMidpoint
open Set MeasureTheory

/-- Probability total variation is half Mathlib's full variation norm.
The bound includes every output event, so ties and arbitrary unions of
labels are covered without a vocabulary-squared union bound. -/
theorem Profile.total_variation {n : Nat} (profile : Profile n) :
    tvDist (kernel profile.scaled).law.toMeasure
      ((Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose)/2≤
      (errorBudget profile.scaled : ℝ) := by
  obtain ⟨event,hahn⟩ := exists_isHahnDecomposition (kernel profile.scaled).law.toMeasure
    ((Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose)
  rw [hahn.tvDist_eq]
  have first := profile.output_event_bound event
  have second := profile.output_event_bound eventᶜ
  linarith [(abs_le.mp first).1,(abs_le.mp first).2,(abs_le.mp second).1,(abs_le.mp second).2]

theorem Profile.total_variation_vocabulary_limit {n : Nat} (profile : Profile n) :
    tvDist (kernel profile.scaled).law.toMeasure
      ((Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose)/2≤
      (1 : ℝ)/50000 := by
  have budget : (errorBudget profile.scaled : ℝ)≤(1 : ℝ)/50000 := by
    have cast : (errorBudget profile.scaled : ℝ)≤((1/50000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr profile.error_budget
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cast
  exact profile.total_variation.trans budget

theorem Profile.source_total_variation {n : Nat} (profile : Profile n)
    (source : PMF (EntropyVector.Bytes (n+1))) (slack : ℝ) (nonnegative : 0≤slack)
    (approximation : LawApproximation source (EntropyVector.byteProgram (n+1)).law 1 (ENNReal.ofReal slack)) :
    tvDist (profile.sourceLaw source).toMeasure
      ((Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose)/2≤
      min 1 ((errorBudget profile.scaled : ℝ)+slack) := by
  obtain ⟨event,hahn⟩ := exists_isHahnDecomposition (profile.sourceLaw source).toMeasure
    ((Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose)
  rw [hahn.tvDist_eq]
  have first := profile.source_event_bound source slack nonnegative approximation event
  have second := profile.source_event_bound source slack nonnegative approximation eventᶜ
  linarith [(abs_le.mp first).1,(abs_le.mp first).2,(abs_le.mp second).1,(abs_le.mp second).2]

end Stochastic.GumbelMidpoint
