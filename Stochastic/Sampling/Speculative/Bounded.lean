-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.CategoricalBounds
public import Stochastic.Sampling.Speculative.Acceptance
public import Stochastic.Randomness.AdditiveSymmetry
@[expose] public section

namespace Stochastic.Speculative
open scoped BigOperators ENNReal

/-- Mapping the executed query program maps its complete finite law. -/
theorem bit_map_law {α β : Type*} {n : Nat} (program : BitProgram α n) (f : α → β) :
    (BitProgram.program (program.map f)).law=(BitProgram.program program).law.map f := by
  rw [← BitProgram.value_law (program.map f),← BitProgram.value_law program,PMF.map_comp]
  congr 1
  funext bits
  exact congrArg Prod.fst (BitProgram.run_map f program bits)

theorem exact_with_slack {α : Type*} (law : PMF α) (slack : ENNReal) : LawApproximation law law 1 slack := by
  constructor
  intro event
  simp only [one_mul]
  exact le_add_of_nonneg_right (by positivity)

noncomputable def Pair.boundedLaw {M : Nat} (pair : Pair M) (fuel : Nat) : PMF (Option (Outcome M)) :=
  (BitProgram.program (pair.sampler fuel)).law

noncomputable def Pair.budgetDefect (M fuel : Nat) : ENNReal :=
  ENNReal.ofReal (((M-1:Nat):ℝ)/2^fuel)+ENNReal.ofReal ((M:ℝ)/2^fuel)

theorem Pair.correction_approx {M : Nat} (pair : Pair M) (i : Fin M) (fuel : Nat) :
    LawApproximation (BitProgram.program (pair.correction i fuel)).law
      ((pair.correctionPMF i).map (fun slot => slot.map (outcome i))) 1
      (ENNReal.ofReal ((M:ℝ)/2^fuel)) := by
  unfold Pair.correction Pair.correctionPMF
  cases h : pair.conditionalMass i with
  | none =>
    simp only [BitProgram.program,BitProgram.evaluation,Program.map_pure,Program.law_pure,PMF.pure_map,Option.map_none]
    exact exact_with_slack (PMF.pure none) _
  | some mass =>
    rw [bit_map_law]
    have ha := (mass.sampler_approx fuel).map (fun slot => slot.map (outcome i))
    simpa only [Nat.add_sub_cancel] using! ha

/-- Two cached DDG stages approximate the exact maximal coupling. A branch
starts immediately after the draft's actual query count, and exhausted fuel
remains in the optional output law. -/
theorem Pair.bounded_approx {M : Nat} (pair : Pair M) (fuel : Nat) :
    LawApproximation (pair.boundedLaw fuel) pair.exactLaw 1 (Pair.budgetDefect M fuel) := by
  let native : Option (Fin M) → PMF (Option (Outcome M)) := fun draft =>
    match draft with
    | none => PMF.pure none
    | some i => (BitProgram.program (pair.correction i fuel)).law
  let reference : Option (Fin M) → PMF (Option (Outcome M)) := fun draft =>
    match draft with
    | none => PMF.pure none
    | some i => (pair.correctionPMF i).map (fun slot => slot.map (outcome i))
  have hn : ∀ draft, LawApproximation (native draft) (reference draft) 1
      (ENNReal.ofReal ((M:ℝ)/2^fuel)) := by
    intro draft
    cases draft with
    | none => exact exact_with_slack (PMF.pure none) _
    | some i => exact pair.correction_approx i fuel
  have h := LawApproximation.bind_finite (pair.draft.sampler_approx fuel) hn
  have ha : pair.boundedLaw fuel=(BitProgram.program (pair.draft.sampler fuel)).law.bind native := by
    unfold Pair.boundedLaw
    rw [pair.program_correct,Program.law_bind]
    congr 1
    funext draft
    cases draft <;> rfl
  have hi : (pair.draft.pmf.map some).bind reference=pair.exactLaw := by
    rw [PMF.bind_map]
    rfl
  rw [ha,← hi]
  exact h

/-- The complete optional executed output approximates the normalized target,
including the exhaustion event, in both event directions. -/
theorem Pair.bounded_output_approx {M : Nat} (pair : Pair M) (fuel : Nat) :
    LawApproximation ((pair.boundedLaw fuel).map (fun result => result.map Outcome.output))
      (pair.target.pmf.map some) 1 (Pair.budgetDefect M fuel) := by
  have h := (pair.bounded_approx fuel).map (fun result => result.map Outcome.output)
  change LawApproximation _ pair.outputLaw 1 _ at h
  rw [pair.outputLaw_exact] at h
  exact h

theorem Pair.bounded_output_reverse {M : Nat} (pair : Pair M) (fuel : Nat) :
    LawApproximation (pair.target.pmf.map some)
      ((pair.boundedLaw fuel).map (fun result => result.map Outcome.output)) 1 (Pair.budgetDefect M fuel) :=
  (pair.bounded_output_approx fuel).additive_symm

end Stochastic.Speculative
