-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Prediction
@[expose] public section
namespace Stochastic.GaussianSmoothing
open MeasureTheory Set ContinuousSampling
open scoped ENNReal

structure ChosenReport (classes : Nat) where
  label : Fin classes
  report : Report
  deriving Repr,DecidableEq

def ChosenReport.certificate {classes : Nat} (result : ChosenReport classes) : Option (Fin classes × ℚ) :=
  if result.report.accepted then some (result.label,result.report.radius) else none

/-- One independent pilot selects the class. Confidence trials execute only
after selection, in the same algorithm syntax with fresh remaining chunks. -/
def chosenAlgorithm (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat) : Algorithm (ChosenReport classes) :=
  ((GaussianVector.algorithm n (parameters center sigma)).map classifier).bind (fun label =>
    (countAlgorithm trials (trialAlgorithm center sigma classifier label)).map
      (fun count => ⟨label,report trials count.val sigma level epsilon threshold fuel n⟩))

theorem chosen_budget (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat) :
    Algorithm.Budget (chosenAlgorithm trials center sigma classifier level epsilon threshold fuel) (n+trials*n) :=
  Algorithm.budget_bind (Algorithm.budget_map (GaussianVector.budget n (parameters center sigma)) classifier)
    (fun label => Algorithm.budget_map (count_budget (trial_budget center sigma classifier label) trials) _)

noncomputable def conditionalLaw (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) (level epsilon threshold : ℚ) (fuel : Nat) : PMF (ChosenReport classes) :=
  (BinomialTrials.program trials (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label))).law.map
    (fun count => ⟨label,report trials count.val sigma level epsilon threshold fuel n⟩)

theorem chosen_law (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat) :
    (Algorithm.compile (chosenAlgorithm trials center sigma classifier level epsilon threshold fuel)).law=
      (nativeClassLaw center sigma classifier).bind
        (fun label => conditionalLaw trials center sigma classifier label level epsilon threshold fuel) := by
  rw [chosenAlgorithm,Algorithm.compile_bind,Algorithm.compile_map,Program.law_bind,Program.law_map]
  congr 1
  funext label
  rw [Algorithm.compile_map,Program.law_map,compile_count]
  have h := binomial_law_congr trials _ _ (trial_law center sigma classifier label)
  exact congrArg (fun p : PMF (Fin (trials+1)) => p.map (fun count =>
    (⟨label,report trials count.val sigma level epsilon threshold fuel n⟩ : ChosenReport classes))) h

end Stochastic.GaussianSmoothing
