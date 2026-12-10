-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Count
public import Stochastic.Statistics.GaussianSmoothing.Radius
public import Stochastic.Statistics.GaussianSmoothing.StoredSource
@[expose] public section

namespace Stochastic.GaussianSmoothing
open MeasureTheory Set
open scoped ENNReal

structure Report where
  trials : Nat
  failures : Nat
  lower : ℚ
  upper : ℚ
  radius : ℚ
  accepted : Bool
  deriving Repr,DecidableEq

def report (trials failures : Nat) (sigma : PositiveParameter) (level epsilon threshold : ℚ) (fuel : Nat) (n : Nat) : Report :=
  let interval := ClopperPearson.interval trials failures level fuel
  ⟨trials,failures,interval.lower,interval.upper,radius sigma threshold,
    radiusGate n epsilon threshold && decide (interval.upper≤epsilon)⟩

def reportWords (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (words : EntropyVector.Words ((trials*n)*4)) : Report :=
  report trials (runCountWords trials center sigma classifier label words).val sigma level epsilon threshold fuel n

def reportFromSource (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (readBytes : USize → IO ByteArray) : IO Report := do
  let count ← countFromSource trials center sigma classifier label readBytes
  return report trials count.val sigma level epsilon threshold fuel n

/-- Validate all stored input and resource profiles before invoking the reader. -/
def reportFromStoredSource (trials : Nat) {n classes : Nat} (center : Fin n → Float) (sigma : Float)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (readBytes : USize → IO ByteArray) : IO Report := do
  unless 0<level && level<1 && 0≤epsilon && epsilon<1 && 0<threshold && fuel≤128 &&
      n≤8192 && trials≤100000 && n*trials≤1000000 do
    throw (IO.userError "Invalid Gaussian confidence or resource profile")
  let some plan := prepare n center sigma
    | throw (IO.userError "Gaussian smoothing requires finite centers and a finite positive scale")
  reportFromSource trials plan.center plan.sigma classifier label level epsilon threshold fuel readBytes

/-- The report includes the exact finite bisection endpoint and executes the
same syntax against fresh four-word chunks or the byte reader. -/
theorem report_words_accepts (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (words : EntropyVector.Words ((trials*n)*4)) :
    (reportWords trials center sigma classifier label level epsilon threshold fuel words).accepted=
      (radiusGate n epsilon threshold && ClopperPearson.accepts trials
        (runCountWords trials center sigma classifier label words).val level epsilon fuel) := rfl

/-- False radius reports from the actual shared-syntax count replay have
Clopper–Pearson coverage for all real perturbations inside the exact radius. -/
theorem report_false_radius (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (level_positive : 0<level) (level_lt_one : level<1) :
    (EntropyVector.seedProgram ((trials*n)*4)).law.toOuterMeasure {words |
      (reportWords trials center sigma classifier label level epsilon threshold fuel words).accepted=true ∧
        ∃ shift : Fin n → ℝ, GaussianProjection.length shift<(radius sigma threshold : ℝ) ∧
          (law (fun i => (center i : ℝ)+shift i) (sigma.value : ℝ) classifier).real {label}≤1/2} ≤
      ENNReal.ofReal (level : ℝ) := by
  have count_bound := ClopperPearson.false_certification trials
    (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label)) level epsilon fuel level_positive level_lt_one
  have outer := ENNReal.ofReal_le_ofReal count_bound
  unfold Measure.real at outer
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete)] at outer
  have count_law := runCountWords_law trials center sigma classifier label
  have transported := congrArg (fun p : PMF (Fin (trials+1)) => p.toOuterMeasure {count |
    ClopperPearson.accepts trials count.val level epsilon fuel=true ∧
      (epsilon : ℝ)<BinomialTrials.probability (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label))}) count_law
  rw [PMF.toOuterMeasure_map_apply] at transported
  rw [← transported] at outer
  apply le_trans (OuterMeasure.mono _ ?_) outer
  intro words bad
  have accepted := Bool.and_eq_true_iff.mp ((report_words_accepts trials center sigma classifier label level epsilon threshold fuel words).symm.trans bad.1)
  refine ⟨accepted.2,?_⟩
  by_contra probability_bound
  obtain ⟨shift,inside,failed_majority⟩ := bad.2
  have majority := valid_radius center sigma classifier label epsilon threshold accepted.1 (le_of_not_gt probability_bound) shift inside
  exact (not_lt_of_ge failed_majority) majority

theorem report_source_false_radius (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (level_positive : 0<level) (level_lt_one : level<1)
    (source : PMF (EntropyVector.Words ((trials*n)*4))) (scale slack : ENNReal)
    (source_law : LawApproximation source (EntropyVector.seedProgram ((trials*n)*4)).law scale slack) :
    source.toOuterMeasure {words |
      (reportWords trials center sigma classifier label level epsilon threshold fuel words).accepted=true ∧
        ∃ shift : Fin n → ℝ, GaussianProjection.length shift<(radius sigma threshold : ℝ) ∧
          (law (fun i => (center i : ℝ)+shift i) (sigma.value : ℝ) classifier).real {label}≤1/2} ≤
      min 1 (scale*ENNReal.ofReal (level : ℝ)+slack) :=
  source_law.transfer _ (report_false_radius trials center sigma classifier label level epsilon threshold fuel level_positive level_lt_one)

end Stochastic.GaussianSmoothing
