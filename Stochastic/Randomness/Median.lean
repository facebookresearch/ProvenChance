-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Pairwise
public import Stochastic.Statistics.MedianBound

@[expose] public section

namespace Stochastic.PairwiseGenerator

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {p : Nat} [Fact p.Prime]

/-- The full randomness budget is two base-`p` digits for each of `2*b+1`
independent blocks. Reusing a seed between blocks does not satisfy this law. -/
def blockSeedProgram (b : Nat) : Program (Fin (2*b+1) → Fin p × Fin p) :=
  Program.iid (2*b+1) seedProgram

def medianEvaluate {α : Type*} [LinearOrder α] (b : Nat) (ops : MeanOps α)
    (n : Nat) (hnp : n ≤ p) (data : Fin p → α) (seeds : Fin (2*b+1) → Fin p × Fin p) : α :=
  Statistics.median b (fun i => evaluate ops n hnp data (seeds i))

def medianEstimate {α : Type*} [LinearOrder α] (b : Nat) (ops : MeanOps α)
    (n : Nat) (hnp : n ≤ p) (data : Fin p → α) : Program α :=
  (blockSeedProgram b).map (medianEvaluate b ops n hnp data)

@[simp] theorem block_seed_mass (b : Nat) (seeds : Fin (2*b+1) → Fin p × Fin p) :
    (blockSeedProgram b).law seeds =
      ((p : ENNReal)⁻¹ * (p : ENNReal)⁻¹)^(2*b+1) := by
  simp only [blockSeedProgram, Program.law_iid_apply, seed_mass, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem block_coordinate_law (b : Nat) (i : Fin (2*b+1)) :
    (blockSeedProgram (p := p) b).law.toMeasure.map (fun seeds => seeds i) = seedLaw := by
  rw [blockSeedProgram, Program.law_iid_toMeasure]
  exact (measurePreserving_eval (fun _ => (seedProgram (p := p)).law.toMeasure) i).map_eq

theorem median_bound (b n : Nat) (hn : 0 < n) (hnp : n ≤ p) (data : Fin p → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hprecision : populationVariance data / ((n : ℝ)*ε^2) ≤ 1/4) :
    (blockSeedProgram b).law.toMeasure
      {seeds | ε ≤ |medianEvaluate b MeanOps.real n hnp data seeds-populationMean data|} ≤
      ENNReal.ofReal (Real.exp (-((2*b+1 : Nat) : ℝ)/8)) := by
  unfold medianEvaluate
  apply Statistics.median_independent_bound (μ := (blockSeedProgram (p := p) b).law.toMeasure) b
    (fun i (seeds : Fin (2*b+1) → Fin p × Fin p) => evaluate MeanOps.real n hnp data (seeds i))
    (fun _ => Measurable.of_discrete)
    ((Program.independent_iid (2*b+1) seedProgram).comp
      (fun _ => evaluate MeanOps.real n hnp data) (fun _ => Measurable.of_discrete))
    (populationMean data) ε
  intro i
  have hm := congrArg (fun m : Measure (Fin p × Fin p) =>
    m {seed | ε ≤ |evaluate MeanOps.real n hnp data seed-populationMean data|})
    (block_coordinate_law (p := p) b i)
  rw [Measure.map_apply (measurable_pi_apply i) (by stoch_measurability)] at hm
  exact hm.trans_le ((chebyshev n hn hnp data ε hε).trans (ENNReal.ofReal_le_ofReal hprecision))

theorem median_rational_real (b n : Nat) (hnp : n ≤ p) (data : Fin p → ℚ)
    (seeds : Fin (2*b+1) → Fin p × Fin p) :
    ((medianEvaluate b MeanOps.rational n hnp data seeds : ℚ) : ℝ) =
      medianEvaluate b MeanOps.real n hnp (fun i => (data i : ℝ)) seeds := by
  unfold medianEvaluate
  rw [Statistics.median_map (fun q : ℚ => (q : ℝ)) (fun _ _ => (Rat.cast_le (K := ℝ)).symm)]
  congr 1
  funext i
  exact evaluate_hom MeanOps.rational MeanOps.real (fun q : ℚ => (q : ℝ))
    MeanOps.rational_real_hom n hnp data (seeds i)

/-- A high-confidence law for the actual executable rational median of
finite-seed blocks. Within a block, pairwise independence is sufficient. -/
theorem rational_median_bound (b n : Nat) (hn : 0 < n) (hnp : n ≤ p) (data : Fin p → ℚ)
    (ε : ℝ) (hε : 0 < ε)
    (hprecision : populationVariance (fun i => (data i : ℝ))/((n : ℝ)*ε^2) ≤ 1/4) :
    (blockSeedProgram b).law.toMeasure {seeds |
      ε ≤ |((medianEvaluate b MeanOps.rational n hnp data seeds : ℚ) : ℝ)-
        populationMean (fun i => (data i : ℝ))|} ≤
      ENNReal.ofReal (Real.exp (-((2*b+1 : Nat) : ℝ)/8)) := by
  simpa only [median_rational_real] using median_bound b n hn hnp
    (fun i => (data i : ℝ)) ε hε hprecision

end Stochastic.PairwiseGenerator
