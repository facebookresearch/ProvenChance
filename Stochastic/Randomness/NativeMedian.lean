-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.FieldSeeds
public import Stochastic.Numeric.AprioriMean
public import Stochastic.Statistics.Range

@[expose] public section

/-!
# Amplification of native means with fresh block seeds

Only the final binary64 value of each block is decoded for ordering. Each
block runs the affine counter and a native forward sum. The a-priori plan
proves finiteness for every seed and bounds round-off without a rational
shadow sum. Fresh words are required between blocks. Entropy rejection is
an explicit output; the probability theorem bounds successful wrong outputs.
-/

namespace Stochastic.NativeMedian

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {p : Nat} [Fact p.Prime]

def block (n : Nat) (hnp : n ≤ p) (data : Fin p → Numeric.Budget.Value)
    (seed : Fin p × Fin p) : ℚ :=
  Numeric.IEEE.observed
    (PairwiseGenerator.evaluate MeanOps.floating n hnp (fun i => (data i).floating) seed)

def evaluate (b n : Nat) (hnp : n ≤ p) (data : Fin p → Numeric.Budget.Value)
    (seeds : Fin (2*b+1) → Fin p × Fin p) : ℚ :=
  Statistics.median b (fun i => block n hnp data (seeds i))

def seededEvaluate (b n : Nat) (hnp : n ≤ Seed64.prime)
    (data : Fin Seed64.prime → Numeric.Budget.Value)
    (words : EntropyVector.Words (2*b+1)) : Option ℚ :=
  (FieldSeeds.decode words).map (evaluate b n hnp data)

theorem block_bound (n : Nat) (hnp : n ≤ p) (plan : Numeric.IEEE.MeanPlan n)
    (data : Fin p → Numeric.Budget.Value) (exact : Fin p → ℝ)
    (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i))
    (hconversion : ∀ i, (data i).radius ≤ plan.conversion)
    (ε : ℝ) (hε : 0 < ε) :
    PairwiseGenerator.seedLaw {seed |
      ε + (plan.radius : ℝ) ≤ |(block n hnp data seed : ℝ) - populationMean exact|} ≤
      ENNReal.ofReal (populationVariance exact / ((n : ℝ) * ε^2)) := by
  apply (measure_mono (show {seed |
      ε + (plan.radius : ℝ) ≤ |(block n hnp data seed : ℝ) - populationMean exact|} ⊆
      {seed | ε ≤ |PairwiseGenerator.evaluate MeanOps.real n hnp exact seed -
        populationMean exact|} from ?_)).trans
    (PairwiseGenerator.chebyshev n plan.positive hnp exact ε hε)
  intro seed hseed
  have he := (Numeric.IEEE.evaluate_roundoff hnp plan data exact hrange hinput
    hconversion seed).2
  have ht := abs_sub_le (block n hnp data seed : ℝ)
    (PairwiseGenerator.evaluate MeanOps.real n hnp exact seed) (populationMean exact)
  change ε + (plan.radius : ℝ) ≤ |(block n hnp data seed : ℝ) - populationMean exact| at hseed
  change ε ≤ |PairwiseGenerator.evaluate MeanOps.real n hnp exact seed - populationMean exact|
  simp only [block, Numeric.IEEE.observed_cast] at ht hseed
  linarith

/-- A rational upper bound for the actual native median under the independent
block law. Conversion error is included once in the numerical plan. -/
theorem evaluate_bound (b n : Nat) (hnp : n ≤ p) (plan : Numeric.IEEE.MeanPlan n)
    (data : Fin p → Numeric.Budget.Value) (exact : Fin p → ℝ)
    (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i))
    (hconversion : ∀ i, (data i).radius ≤ plan.conversion)
    (ε : ℝ) (hε : 0 < ε)
    (hprecision : populationVariance exact / ((n : ℝ) * ε^2) ≤ 1/4) :
    (PairwiseGenerator.blockSeedProgram (p := p) b).law.toMeasure {seeds |
      ε + (plan.radius : ℝ) ≤ |(evaluate b n hnp data seeds : ℝ) - populationMean exact|} ≤
        ENNReal.ofReal (((8/9 : ℚ)^(2*b+1) : ℚ) : ℝ) := by
  have hcast : ∀ seeds, (evaluate b n hnp data seeds : ℝ) =
      Statistics.median b (fun i => (block n hnp data (seeds i) : ℝ)) := by
    intro seeds
    exact Statistics.median_map (fun q : ℚ => (q : ℝ))
      (fun _ _ => (Rat.cast_le (K := ℝ)).symm) b _
  simp only [hcast]
  apply (Statistics.median_independent_bound
    (μ := (PairwiseGenerator.blockSeedProgram (p := p) b).law.toMeasure) b
    (fun i seeds => (block n hnp data (seeds i) : ℝ))
    (fun _ => Measurable.of_discrete)
    ((Program.independent_iid (2*b+1) (PairwiseGenerator.seedProgram (p := p))).comp
      (fun _ seed => (block n hnp data seed : ℝ)) (fun _ => Measurable.of_discrete))
    (populationMean exact) (ε + (plan.radius : ℝ)) ?_).trans
      (ENNReal.ofReal_le_ofReal (Statistics.amplification_rational (2*b+1)))
  intro i
  have hm := congrArg (fun m : Measure (Fin p × Fin p) => m {seed |
    ε + (plan.radius : ℝ) ≤ |(block n hnp data seed : ℝ) - populationMean exact|})
    (PairwiseGenerator.block_coordinate_law (p := p) b i)
  rw [Measure.map_apply (measurable_pi_apply i) (by stoch_measurability)] at hm
  exact hm.trans_le ((block_bound n hnp plan data exact hrange hinput hconversion ε hε).trans
    (ENNReal.ofReal_le_ofReal hprecision))

/-- The executed word decoder and native median satisfy the same successful
error bound. The theorem uses the whole uniform word-vector law. -/
theorem seeded_bound (b n : Nat) (hnp : n ≤ Seed64.prime) (plan : Numeric.IEEE.MeanPlan n)
    (data : Fin Seed64.prime → Numeric.Budget.Value) (exact : Fin Seed64.prime → ℝ)
    (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i))
    (hconversion : ∀ i, (data i).radius ≤ plan.conversion)
    (ε : ℝ) (hε : 0 < ε)
    (hprecision : populationVariance exact / ((n : ℝ) * ε^2) ≤ 1/4) :
    (EntropyVector.seedProgram (2*b+1)).law.toOuterMeasure {words |
      Seed64.supported (fun output : ℚ =>
        ε + (plan.radius : ℝ) ≤ |(output : ℝ) - populationMean exact|)
        (seededEvaluate b n hnp data words)} ≤
      ENNReal.ofReal (((8/9 : ℚ)^(2*b+1) : ℚ) : ℝ) := by
  have hset : {words | Seed64.supported (fun output : ℚ =>
      ε + (plan.radius : ℝ) ≤ |(output : ℝ) - populationMean exact|)
      (seededEvaluate b n hnp data words)} =
      {words | Seed64.supported (fun seeds =>
        ε + (plan.radius : ℝ) ≤ |(evaluate b n hnp data seeds : ℝ) - populationMean exact|)
        (FieldSeeds.decode words)} := by
    ext words
    cases h : FieldSeeds.decode words <;> simp [seededEvaluate, h, Seed64.supported]
  rw [hset]
  apply (FieldSeeds.supported_event_le (2*b+1) _).trans
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure]
  exact evaluate_bound b n hnp plan data exact hrange hinput hconversion ε hε hprecision

end Stochastic.NativeMedian
