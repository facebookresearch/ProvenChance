-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Words
public import Stochastic.Randomness.TotalVariation
@[expose] public section

namespace Stochastic.Speculative
open MeasureTheory
open scoped ENNReal

/-- Finite-budget total variation uses exact normalized stored-Float weights. -/
theorem Plan.output_tv {M : Nat} (plan : Plan M) :
    tvDist ((EntropyVector.seedProgram plan.words).law.map
      (fun words => (plan.runWords words).1.map Outcome.output)).toMeasure
      (plan.pair.target.pmf.map some).toMeasure/2 ≤ (budgetError M plan.fuel:ℝ) :=
  LawApproximation.probability_tv_le _ (by exact_mod_cast budgetError_nonnegative M plan.fuel)
    plan.runWords_output_approx

noncomputable def referenceRead (W : Nat) : PMF (Except String ByteArray) :=
  (EntropyVector.seedProgram W).law.map (fun words => .ok (EntropyVector.encode words))

def Plan.readOutput {M : Nat} (plan : Plan M) (read : Except String ByteArray) : Except String (Option (Fin M)) :=
  (plan.interpretRead read).map (fun result => result.1.map Outcome.output)

@[simp] theorem Plan.readOutput_encode {M : Nat} (plan : Plan M) (words : EntropyVector.Words plan.words) :
    plan.readOutput (.ok (EntropyVector.encode words))=.ok ((plan.runWords words).1.map Outcome.output) := by
  rw [Plan.readOutput,plan.interpretRead_encode]
  rfl

/-- Whole-reader laws include errors and malformed arrays. The reference
codec is derived from a complete uniform word vector. -/
theorem Plan.reference_read_approx {M : Nat} (plan : Plan M) :
    LawApproximation ((referenceRead plan.words).map plan.readOutput)
      ((plan.pair.target.pmf.map some).map Except.ok) 1 (ENNReal.ofReal (budgetError M plan.fuel:ℝ)) := by
  have h := plan.runWords_output_approx.map (Except.ok (ε := String))
  rw [referenceRead,PMF.map_comp]
  have he : plan.readOutput ∘ (fun words => (Except.ok (EntropyVector.encode words):Except String ByteArray))=
      (Except.ok (ε := String)) ∘ (fun words => (plan.runWords words).1.map Outcome.output) := by
    funext words
    simp only [Function.comp_def,plan.readOutput_encode]
  rw [he,← PMF.map_comp]
  exact h

/-- An actual complete read law transfers to the same executable decoder.
Source defect and finite-budget defect compose once, without a vocabulary
cardinality factor or an IID assertion about a physical device. -/
theorem Plan.actual_read_approx {M : Nat} (plan : Plan M) (actual : PMF (Except String ByteArray))
    (scale slack : ENNReal) (source : LawApproximation actual (referenceRead plan.words) scale slack) :
    LawApproximation (actual.map plan.readOutput) ((plan.pair.target.pmf.map some).map Except.ok) scale
      (slack+scale*ENNReal.ofReal (budgetError M plan.fuel:ℝ)) := by
  have h := (source.map plan.readOutput).trans plan.reference_read_approx
  simpa only [mul_one] using! h

end Stochastic.Speculative
