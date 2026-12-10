-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.ChosenCertificate
@[expose] public section
namespace Stochastic.GaussianSmoothing
open MeasureTheory ContinuousSampling
open scoped ENNReal

def runChosenWords (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat)
    (words : EntropyVector.Words ((n+trials*n)*4)) : ChosenReport classes :=
  Algorithm.replay (chosenAlgorithm trials center sigma classifier level epsilon threshold fuel) (n+trials*n)
    (chosen_budget trials center sigma classifier level epsilon threshold fuel) (SeededTrials.blockEquiv (n+trials*n) 4 words)

theorem runChosenWords_law (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat) :
    (EntropyVector.seedProgram ((n+trials*n)*4)).law.map (runChosenWords trials center sigma classifier level epsilon threshold fuel)=
      (Algorithm.compile (chosenAlgorithm trials center sigma classifier level epsilon threshold fuel)).law := by
  have h := congrArg (fun p : PMF (Algorithm.Chunks (n+trials*n)) => p.map
    (Algorithm.replay (chosenAlgorithm trials center sigma classifier level epsilon threshold fuel) (n+trials*n)
      (chosen_budget trials center sigma classifier level epsilon threshold fuel))) (SeededTrials.block_law (n+trials*n) 4)
  rw [Algorithm.replay_law,PMF.map_comp] at h
  have function : Algorithm.replay (chosenAlgorithm trials center sigma classifier level epsilon threshold fuel) (n+trials*n)
      (chosen_budget trials center sigma classifier level epsilon threshold fuel) ∘ SeededTrials.blockEquiv (n+trials*n) 4=
        runChosenWords trials center sigma classifier level epsilon threshold fuel := rfl
  rw [function] at h
  exact h

def chosenFromSource (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat)
    (readBytes : USize → IO ByteArray) : IO (ChosenReport classes) :=
  Algorithm.runFromSource (chosenAlgorithm trials center sigma classifier level epsilon threshold fuel) readBytes

/-- The resource limit includes the independent pilot, including when there
are no confidence trials. All validation precedes the first entropy read. -/
def chosenFromStoredSource (trials : Nat) {n classes : Nat} (center : Fin n → Float) (sigma : Float)
    (classifier : (Fin n → Float) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat)
    (readBytes : USize → IO ByteArray) : IO (ChosenReport classes) := do
  unless decide (0<level ∧ level<1 ∧ 0≤epsilon ∧ epsilon<1 ∧ 0<threshold ∧ fuel≤128 ∧
      n≤8192 ∧ trials≤100000 ∧ n+trials*n≤1000000) do
    throw (IO.userError "Invalid Gaussian confidence or resource profile")
  let some plan := prepare n center sigma
    | throw (IO.userError "Gaussian smoothing requires finite centers and a finite positive scale")
  chosenFromSource trials plan.center plan.sigma classifier level epsilon threshold fuel readBytes

theorem ChosenReport.certificate_some {classes : Nat} (result : ChosenReport classes)
    (label : Fin classes) (r : ℚ) :
    result.certificate=some (label,r) ↔
      result.report.accepted=true ∧ result.label=label ∧ result.report.radius=r := by
  unfold ChosenReport.certificate
  by_cases accepted : result.report.accepted=true
  · simp only [accepted,↓reduceIte,Option.some.injEq,Prod.mk.injEq,true_and]
  · simp [accepted]

noncomputable def badCertificate {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) : Set (ChosenReport classes) :=
  {result | ∃ label r, result.certificate=some (label,r) ∧ ∃ shift : Fin n → ℝ,
    GaussianProjection.length shift<(r : ℝ) ∧
      prediction (fun i => center i+shift i) sigma classifier≠label}

theorem badCertificate_eq {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) :
    badCertificate center sigma classifier=badPrediction center sigma classifier := by
  ext result
  constructor
  · rintro ⟨label,r,certificate,shift,inside,different⟩
    obtain ⟨accepted,same_label,same_radius⟩ := result.certificate_some label r |>.mp certificate
    exact ⟨accepted,shift,same_radius ▸ inside,same_label ▸ different⟩
  · rintro ⟨accepted,shift,inside,different⟩
    exact ⟨result.label,result.report.radius,
      (result.certificate_some _ _).mpr ⟨accepted,rfl,rfl⟩,shift,inside,different⟩

/-- Coverage applies to the actually returned class and radius, chosen by
the pilot and certified by fresh confidence trials of the same program. -/
theorem chosen_words_false_certificate (trials : Nat) {n classes : Nat} (center : Fin n → ℚ)
    (sigma : PositiveParameter) (classifier : (Fin n → Float) → Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (level_positive : 0<level) (level_lt_one : level<1) :
    (EntropyVector.seedProgram ((n+trials*n)*4)).law.toOuterMeasure
      ((runChosenWords trials center sigma classifier level epsilon threshold fuel) ⁻¹'
        badCertificate (fun i => (center i : ℝ)) (sigma.value : ℝ) classifier) ≤
      ENNReal.ofReal (level : ℝ) := by
  have transported := congrArg (fun p : PMF (ChosenReport classes) => p.toOuterMeasure
    (badCertificate (fun i => (center i : ℝ)) (sigma.value : ℝ) classifier))
    (runChosenWords_law trials center sigma classifier level epsilon threshold fuel)
  rw [PMF.toOuterMeasure_map_apply,badCertificate_eq] at transported
  rw [badCertificate_eq,transported]
  exact chosen_bad_prediction trials center sigma classifier level epsilon threshold fuel level_positive level_lt_one

theorem chosen_source_false_certificate (trials : Nat) {n classes : Nat} (center : Fin n → ℚ)
    (sigma : PositiveParameter) (classifier : (Fin n → Float) → Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (level_positive : 0<level) (level_lt_one : level<1)
    (source : PMF (EntropyVector.Words ((n+trials*n)*4))) (scale slack : ENNReal)
    (source_law : LawApproximation source (EntropyVector.seedProgram ((n+trials*n)*4)).law scale slack) :
    source.toOuterMeasure
      ((runChosenWords trials center sigma classifier level epsilon threshold fuel) ⁻¹'
        badCertificate (fun i => (center i : ℝ)) (sigma.value : ℝ) classifier) ≤
      min 1 (scale*ENNReal.ofReal (level : ℝ)+slack) :=
  source_law.transfer _ (chosen_words_false_certificate trials center sigma classifier level epsilon threshold fuel
    level_positive level_lt_one)

end Stochastic.GaussianSmoothing
