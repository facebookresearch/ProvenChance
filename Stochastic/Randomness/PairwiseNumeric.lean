-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Pairwise
public import Stochastic.Numeric.Mean

@[expose] public section

namespace Stochastic.PairwiseGenerator.Budgeted

open MeasureTheory
open Numeric.Budget
open scoped ENNReal

def operations (sumPlan divisionPlan : Plan) : MeanOps (Option Value) where
  zero := some zero
  add := fun a b => a.bind (fun x => b.bind (fun y => add sumPlan x y))
  divideByNat := fun value n =>
    if hn : 0 < n then
      (Count.checked n).bind (fun count => finishMean divisionPlan n hn count value)
    else none

variable {p : Nat} [Fact p.Prime]

/-- Streaming binary64 execution uses the actual affine seed generator. Each
addition is checked against its preselected local budget; no rational shadow
of the complete trajectory is stored. -/
def estimate (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n) (hnp : n ≤ p)
    (count : Count n) (data : Fin p → Value) (seed : Fin p × Fin p) : Option Value :=
  finishMean divisionPlan n hn count
    (foldCounters (operations sumPlan divisionPlan) (fun i => some (data i)) seed n 0
      (by simpa only [Nat.zero_add] using hnp) (some zero))

theorem estimate_eq (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n) (hnp : n ≤ p)
    (count : Count n) (data : Fin p → Value) (seed : Fin p × Fin p) :
    estimate sumPlan divisionPlan n hn hnp count data seed =
      meanValue sumPlan divisionPlan n hn count data (counters n hnp seed) := by
  unfold estimate
  rw [foldCounters_eq]
  simp only [Nat.zero_add]
  rfl

theorem estimate_sound (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n) (hnp : n ≤ p)
    (count : Count n) (data : Fin p → Value) (exact : Fin p → ℝ)
    (hdata : ∀ i, (data i).Related (exact i)) (r : ℚ) (hr : ∀ i, (data i).radius ≤ r)
    (seed : Fin p × Fin p) (result : Value)
    (h : estimate sumPlan divisionPlan n hn hnp count data seed = some result) :
    result.Related (evaluate MeanOps.real n hnp exact seed) ∧
      result.radius ≤ meanRadius sumPlan divisionPlan r := by
  rw [estimate_eq] at h
  have hs := meanValue_sound sumPlan divisionPlan n hn count data exact hdata r hr
    (counters n hnp seed) result h
  simpa only [evaluate_real] using hs

/-- A useful finite-seed law for the actual budgeted Float observable. It uses
uniform independent base-`p` seed digits, not an IID assumption about the
deterministic output sequence. Numerical failure remains a separate event. -/
theorem chebyshev (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n) (hnp : n ≤ p)
    (count : Count n) (data : Fin p → Value) (exact : Fin p → ℝ)
    (hdata : ∀ i, (data i).Related (exact i)) (r : ℚ) (hr : ∀ i, (data i).radius ≤ r)
    (ε : ℝ) (hε : 0 < ε) :
    seedLaw {seed | Numeric.Analysis.bad (populationMean exact) ε
      (meanRadius sumPlan divisionPlan r) (estimate sumPlan divisionPlan n hn hnp count data seed)} ≤
      ENNReal.ofReal (populationVariance exact/((n : ℝ)*ε^2)) := by
  apply (measure_mono (show
    {seed | Numeric.Analysis.bad (populationMean exact) ε (meanRadius sumPlan divisionPlan r)
        (estimate sumPlan divisionPlan n hn hnp count data seed)} ⊆
      {seed | ε ≤ |evaluate MeanOps.real n hnp exact seed-populationMean exact|} from ?_)).trans
    (PairwiseGenerator.chebyshev n hn hnp exact ε hε)
  intro seed hbad
  cases he : estimate sumPlan divisionPlan n hn hnp count data seed with
  | none => simp only [Set.mem_ofPred_eq, he, Numeric.Analysis.bad] at hbad
  | some result =>
    obtain ⟨hrel, hrad⟩ := estimate_sound sumPlan divisionPlan n hn hnp count data exact hdata r hr
      seed result he
    have herr : |(result.represented : ℝ)-evaluate MeanOps.real n hnp exact seed| ≤
        (meanRadius sumPlan divisionPlan r : ℝ) :=
      hrel.trans (by exact_mod_cast hrad)
    change Numeric.Analysis.bad (populationMean exact) ε (meanRadius sumPlan divisionPlan r)
      (estimate sumPlan divisionPlan n hn hnp count data seed) at hbad
    rw [he] at hbad
    change ε+(meanRadius sumPlan divisionPlan r : ℝ) ≤
      |(result.represented : ℝ)-populationMean exact| at hbad
    change ε ≤ |evaluate MeanOps.real n hnp exact seed-populationMean exact|
    linarith [abs_sub_le (result.represented : ℝ) (evaluate MeanOps.real n hnp exact seed)
      (populationMean exact)]

end Stochastic.PairwiseGenerator.Budgeted
