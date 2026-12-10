-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativeConfidence
public import Stochastic.Statistics.ConfidenceBudget

@[expose] public section

namespace Stochastic.NativeAnytime

open MeasureTheory
open scoped ENNReal

variable {m : Nat} {input : Fin m → Input.Number}

theorem run_positive (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients order) :
    0 < (run order plan hm D rule seed).value.count := by
  rw [(run_prefix order plan hm D rule seed).1]
  have hN := plan.positive
  cases N with
  | zero => omega
  | succ n =>
    have hd : done order profile D rule initial = false := rfl
    rw [run, CounterFold.scan, hd]
    simp only [Bool.false_eq_true, ↓reduceIte, Stopped.advance]
    exact Nat.succ_pos _

theorem run_finite (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients order) :
    (run order plan hm D rule seed).value.mean.isFinite = true := by
  have hp := run_prefix order plan hm D rule seed
  rw [hp.2.2]
  apply estimate_finite order plan hm _ _ hp.2.1 seed
  rw [← hp.1]
  exact run_positive order plan hm D rule seed

theorem precision_halted (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (epsilon : ℚ) (seed : Coefficients order)
    (h : (run order plan hm D (.precision epsilon) seed).halted = true) :
    radius order profile D (run order plan hm D (.precision epsilon) seed).value.count ≤ epsilon := by
  have hd := run_halted order plan hm D (.precision epsilon) seed h
  have hn := run_positive order plan hm D (.precision epsilon) seed
  simpa only [done, Nat.ne_of_gt hn, ↓reduceIte, decide_eq_true_eq] using hd

theorem sign_halted (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (seed : Coefficients order)
    (h : (run order plan hm D .sign seed).halted = true) :
    radius order profile D (run order plan hm D .sign seed).value.count <
      |Numeric.IEEE.observed (run order plan hm D .sign seed).value.mean| := by
  have hd := run_halted order plan hm D .sign seed h
  have hn := run_positive order plan hm D .sign seed
  simpa only [done, Nat.ne_of_gt hn, ↓reduceIte, decide_eq_true_eq] using hd

theorem seededRun_none_iff (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule)
    (source : EntropyVector.Words (words order)) :
    seededRun order plan hm D rule source = none ↔ PolynomialSeeds.decode source = none := by
  simp only [seededRun, Option.map_eq_none_iff]

theorem seeded_finite (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule)
    (source : EntropyVector.Words (words order)) (result : Stopped State)
    (h : seededRun order plan hm D rule source = some result) :
    0 < result.value.count ∧ result.value.mean.isFinite = true := by
  obtain ⟨seed, _, hr⟩ := Option.map_eq_some_iff.mp h
  subst result
  exact ⟨run_positive order plan hm D rule seed, run_finite order plan hm D rule seed⟩

/-- Error-level selection is part of the verified executable calculation,
rather than an unchecked Float approximation to the requested level. -/
theorem seeded_stopped_level (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (delta : ℚ) (hdelta : 0 < delta) (rule : Rule) :
    (EntropyVector.seedProgram (words order)).law.toOuterMeasure {source |
      Seed64.supported (fun result : Stopped State => 0 < result.value.count ∧
        (radius order profile (FiniteStitch.confidenceBudget (epochCount N) delta) result.value.count : ℝ) ≤
          |(Numeric.IEEE.observed result.value.mean : ℝ) -
            (rationalPopulationMean (fun j => (input j).rational) : ℝ)|)
        (seededRun order plan hm (FiniteStitch.confidenceBudget (epochCount N) delta) rule source)} ≤
      ENNReal.ofReal (delta : ℝ) := by
  apply (seeded_stopped_bound order plan hm _
    (FiniteStitch.confidenceBudget_positive _ _) rule).trans
  apply ENNReal.ofReal_le_ofReal
  have hc := Rat.cast_le (K := ℝ).mpr
    (FiniteStitch.confidenceBudget_bound (epochCount N) delta hdelta).le
  simpa only [Rat.cast_div, Rat.cast_natCast] using hc

theorem seeded_rejection_mass (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (rule : Rule) :
    (EntropyVector.seedProgram (words order)).law.toOuterMeasure
      {source | seededRun order plan hm D rule source = none} = 1-FieldSeeds.successMass (words order) := by
  rw [← PolynomialSeeds.failure_mass]
  simp only [PolynomialSeeds.program, Program.law_map, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, seededRun_none_iff]
  rfl

end Stochastic.NativeAnytime
