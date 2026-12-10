-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Loop
public import Stochastic.Analysis.SGD

@[expose] public section

namespace Stochastic.SGD

open MeasureTheory
open scoped ENNReal

theorem fold_count {α : Type*} {m : Nat} (ops : GradientOps α) (data : Fin m → α)
    (n : Nat) (state : Nat × α) (indices : Fin n → Fin m) :
    (Program.foldValues (step ops data) n state indices).1 = state.1 + n := by
  induction n generalizing state with
  | zero => simp [Program.foldValues]
  | succ n ih =>
    rw [Program.foldValues, ih]
    simp only [step]
    omega

/-- A tolerance test requires at least one update, so an initial guess cannot
masquerade as a sampled result. The center is computed once by the caller. -/
def within (center ε : ℚ) (state : Nat × ℚ) : Bool :=
  decide (0 < state.1 ∧ |state.2 - center| < ε)

/-- Executable quadratic SGD with an exact stopping decision. The loop reports
its consumed samples and whether it stopped before its horizon expired. -/
def untilTolerance (fuel m : Nat) (hm : 0 < m) (data : Fin m → ℚ)
    (initial ε : ℚ) : Program (Stopped (Nat × ℚ)) :=
  let center := rationalPopulationMean data
  Program.loopUntil fuel (Program.uniform m hm) (step GradientOps.rational data)
    (within center ε) (0, initial)

def untilToleranceAudited (fuel m : Nat) (hm : 0 < m) (data : Fin m → Input.Number)
    (initial : Input.Number) (ε : ℚ) : Program (Stopped (Nat × Input.Number)) :=
  let center := rationalPopulationMean (fun i => (data i).rational)
  Program.loopUntil fuel (Program.uniform m hm) (step GradientOps.audited data)
    (fun state => within center ε (state.1, state.2.rational)) (0, initial)

/-- The reference projection preserves the complete stopping protocol,
including the number of draws and the distinction between stop and timeout. -/
theorem untilToleranceAudited_reference (fuel m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (ε : ℚ) :
    (untilToleranceAudited fuel m hm data initial ε).map
        (Stopped.map (fun state => (state.1, state.2.rational))) =
      untilTolerance fuel m hm (fun i => (data i).rational) initial.rational ε := by
  unfold untilToleranceAudited untilTolerance
  apply Program.loopUntil_map
  · intro state i
    rfl
  · intro state
    rfl

/-- This is a probability bound for timeout of the actual executable stopping
program, derived from its fixed-horizon SGD law. -/
theorem untilTolerance_timeout_bound (N : Nat) (hN : 0 < N) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial ε : ℚ) (hε : 0 < ε) :
    (untilTolerance N m hm data initial ε).law.toOuterMeasure {r | r.halted = false} ≤
      ENNReal.ofReal (rationalDeviationBound data N ε : ℝ) := by
  have hfixed := rationalDeviationBound_correct N hN m hm data ε hε
  rw [← rational_eq_mean N hN m hm data initial, estimate,
    Program.law_map, PMF.toOuterMeasure_map_apply] at hfixed
  unfold untilTolerance
  apply le_trans (Program.until_timeout_bound N (Program.uniform m hm)
    (step GradientOps.rational data) (within (rationalPopulationMean data) ε) (0, initial))
  rw [Program.foldSamples_eq_map_iid, Program.law_map,
    PMF.toOuterMeasure_map_apply] at hfixed ⊢
  apply le_trans (OuterMeasure.mono _ ?_) hfixed
  intro indices htimeout
  have hc := fold_count GradientOps.rational data N (0, initial) indices
  simp only [zero_add] at hc
  have hnot : ¬ (0 < (Program.foldValues (step GradientOps.rational data) N (0, initial)
      indices).1 ∧ |(Program.foldValues (step GradientOps.rational data) N (0, initial)
      indices).2 - rationalPopulationMean data| < ε) := by
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, within, decide_eq_false_iff_not] using htimeout
  have hcount : 0 < (Program.foldValues (step GradientOps.rational data) N (0, initial)
      indices).1 := by rw [hc]; exact hN
  have hlarge : ε ≤ |(Program.foldValues (step GradientOps.rational data) N (0, initial)
      indices).2 - rationalPopulationMean data| := le_of_not_gt (fun h => hnot ⟨hcount, h⟩)
  change (ε : ℝ) ≤ |((Program.foldValues (step GradientOps.rational data) N (0, initial)
    indices).2 : ℝ) - populationMean (fun i => (data i : ℝ))|
  rw [← rationalPopulationMean_cast]
  exact_mod_cast hlarge

theorem untilToleranceAudited_timeout_bound (N : Nat) (hN : 0 < N) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (ε : ℚ) (hε : 0 < ε) :
    (untilToleranceAudited N m hm data initial ε).law.toOuterMeasure {r | r.halted = false} ≤
      ENNReal.ofReal (rationalDeviationBound (fun i => (data i).rational) N ε : ℝ) := by
  have h := untilTolerance_timeout_bound N hN m hm
    (fun i => (data i).rational) initial.rational ε hε
  rw [← untilToleranceAudited_reference, Program.law_map,
    PMF.toOuterMeasure_map_apply] at h
  exact h

end Stochastic.SGD
