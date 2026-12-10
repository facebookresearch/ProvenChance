-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Bounded
public import Stochastic.Sampling.Speculative.Float
public import Stochastic.Sampling.BitWordRefinement
@[expose] public section

namespace Stochastic.Speculative
open scoped BigOperators ENNReal

def budgetError (M fuel : Nat) : ℚ := ((M-1:Nat)+M:Nat)/((2:Nat)^fuel)

theorem budgetError_nonnegative (M fuel : Nat) : 0 ≤ budgetError M fuel := by
  unfold budgetError
  positivity

theorem budgetDefect_exact (M fuel : Nat) : Pair.budgetDefect M fuel=ENNReal.ofReal (budgetError M fuel:ℝ) := by
  unfold Pair.budgetDefect budgetError
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast
  rw [add_div]

theorem budgetError_formula (M fuel : Nat) (hM : 0<M) :
    budgetError M fuel=((2*M-1:Nat):ℚ)/(2:ℚ)^fuel := by
  have he : M-1+M=2*M-1 := by omega
  unfold budgetError
  rw [he]
  norm_cast

def Plan.words {M : Nat} (plan : Plan M) : Nat := (plan.fuel+plan.fuel+63)/64

theorem Plan.word_budget {M : Nat} (plan : Plan M) : plan.fuel+plan.fuel ≤ plan.words*64 := by
  unfold Plan.words
  omega

def Plan.runWords {M : Nat} (plan : Plan M) (words : EntropyVector.Words plan.words) : Option (Outcome M) × Nat :=
  BitProgram.fromWords (plan.pair.sampler plan.fuel) plan.word_budget words

theorem Plan.runWords_law {M : Nat} (plan : Plan M) :
    (EntropyVector.seedProgram plan.words).law.map plan.runWords=(BitProgram.evaluation (plan.pair.sampler plan.fuel)).law :=
  BitProgram.word_law _ _

theorem Plan.runWords_value_law {M : Nat} (plan : Plan M) :
    (EntropyVector.seedProgram plan.words).law.map (fun words => (plan.runWords words).1)=plan.pair.boundedLaw plan.fuel :=
  BitProgram.word_value_law _ _

/-- A complete finite word vector executes the same sampler and reports its
actual consumed prefix; no pseudo-random expansion supplies additional bits. -/
theorem Plan.runWords_output_approx {M : Nat} (plan : Plan M) :
    LawApproximation ((EntropyVector.seedProgram plan.words).law.map
      (fun words => (plan.runWords words).1.map Outcome.output)) (plan.pair.target.pmf.map some) 1
      (ENNReal.ofReal (budgetError M plan.fuel:ℝ)) := by
  have h := plan.pair.bounded_output_approx plan.fuel
  rw [budgetDefect_exact,← plan.runWords_value_law,PMF.map_comp] at h
  exact h

def Plan.interpretRead {M : Nat} (plan : Plan M) (read : Except String ByteArray) : Except String (Option (Outcome M) × Nat) := do
  let bytes ← read
  let words ← EntropyVector.decode plan.words bytes
  return plan.runWords words

@[simp] theorem Plan.interpretRead_encode {M : Nat} (plan : Plan M) (words : EntropyVector.Words plan.words) :
    plan.interpretRead (.ok (EntropyVector.encode words))=.ok (plan.runWords words) := by
  unfold Plan.interpretRead
  change (Except.ok (EntropyVector.encode words)).bind
    (fun bytes => (EntropyVector.decode plan.words bytes).bind (fun values => Except.ok (plan.runWords values))) = _
  rw [Except.bind,EntropyVector.decode_encode,Except.bind]

@[simp] theorem Plan.interpretRead_error {M : Nat} (plan : Plan M) (reason : String) :
    plan.interpretRead (.error reason)=.error reason := rfl

/-- The whole-reader entry point checks the Float/resource profile before one
exact-length entropy request; malformed reads and exceptions are retained. -/
def Plan.fromWholeSource {M : Nat} (plan : Plan M) (reader : USize → IO ByteArray) : IO (Option (Outcome M) × Nat) := do
  let words ← EntropyVector.fromSource reader plan.words
  return plan.runWords words

def floatFromWholeSource {M : Nat} (target draft : Vector Float M) (fuel : Nat)
    (reader : USize → IO ByteArray) : IO (Option (Option (Outcome M) × Nat)) := do
  match prepareFloat target draft fuel with
  | none => return none
  | some plan => return some (← plan.toPlan.fromWholeSource reader)

end Stochastic.Speculative
