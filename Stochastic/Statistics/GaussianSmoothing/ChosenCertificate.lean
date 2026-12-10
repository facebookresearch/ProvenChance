-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Chosen
@[expose] public section
namespace Stochastic.GaussianSmoothing
open MeasureTheory Set ContinuousSampling
open scoped ENNReal

noncomputable def badPrediction {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) : Set (ChosenReport classes) :=
  {result | result.report.accepted=true ∧ ∃ shift : Fin n → ℝ,
    GaussianProjection.length shift<(result.report.radius : ℝ) ∧
      prediction (fun i => center i+shift i) sigma classifier≠result.label}

/-- Conditional confidence coverage is uniform in the selected class. -/
theorem conditional_bad_prediction (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (level_positive : 0<level) (level_lt_one : level<1) :
    (conditionalLaw trials center sigma classifier label level epsilon threshold fuel).toOuterMeasure
      (badPrediction (fun i => (center i : ℝ)) (sigma.value : ℝ) classifier) ≤ ENNReal.ofReal (level : ℝ) := by
  let lift : Fin (trials+1) → ChosenReport classes :=
    fun count => ⟨label,report trials count.val sigma level epsilon threshold fuel n⟩
  let bad := badPrediction (fun i => (center i : ℝ)) (sigma.value : ℝ) classifier
  have transported := congrArg (fun p : PMF (Fin (trials+1)) => p.toOuterMeasure (lift ⁻¹' bad))
    (runCountWords_law trials center sigma classifier label)
  rw [PMF.toOuterMeasure_map_apply] at transported
  unfold conditionalLaw
  rw [PMF.toOuterMeasure_map_apply]
  change (BinomialTrials.program trials (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label))).law.toOuterMeasure (lift ⁻¹' bad) ≤ _
  rw [← transported]
  apply le_trans (OuterMeasure.mono _ ?_)
    (report_false_radius trials center sigma classifier label level epsilon threshold fuel level_positive level_lt_one)
  intro words rejected
  refine ⟨rejected.1,?_⟩
  obtain ⟨shift,inside,different⟩ := rejected.2
  refine ⟨shift,inside,?_⟩
  by_contra no_failure
  have same := majority_prediction (fun i => (center i : ℝ)+shift i) (sigma.value : ℝ) classifier label
    (lt_of_not_ge no_failure)
  exact different same

/-- The class is selected by a real pilot execution, yet no class-count
penalty and no pilot sampler-error penalty enter the confidence level. -/
theorem chosen_bad_prediction (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat)
    (level_positive : 0<level) (level_lt_one : level<1) :
    (Algorithm.compile (chosenAlgorithm trials center sigma classifier level epsilon threshold fuel)).law.toOuterMeasure
      (badPrediction (fun i => (center i : ℝ)) (sigma.value : ℝ) classifier) ≤ ENNReal.ofReal (level : ℝ) := by
  rw [chosen_law,PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' label, nativeClassLaw center sigma classifier label*ENNReal.ofReal (level : ℝ) := by
      apply tsum_le_tsum
      intro label
      exact mul_le_mul' le_rfl (conditional_bad_prediction trials center sigma classifier label
        level epsilon threshold fuel level_positive level_lt_one)
    _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

end Stochastic.GaussianSmoothing
