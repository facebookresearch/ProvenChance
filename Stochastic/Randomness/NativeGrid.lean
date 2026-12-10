-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativePopulation

@[expose] public section

/-! Predeclared finite checkpoint intervals for the native median. The same
block seeds may be reused at every checkpoint. The simultaneous guarantee
uses a union bound and requires no independence between checkpoints. -/

namespace Stochastic.NativeMedian

open MeasureTheory
open scoped ENNReal BigOperators

structure Checkpoint {m : Nat} {input : Fin m → Input.Number}
    (profile : Numeric.InputProfile input) where
  samples : Nat
  setup : profile.MeanSetup samples
  field_horizon : samples ≤ Seed64.prime
  epsilon : ℚ
  epsilon_positive : 0 < epsilon
  precision_valid : precision profile samples epsilon

def Checkpoint.output {m : Nat} {input : Fin m → Input.Number}
    {profile : Numeric.InputProfile input} (point : Checkpoint profile) (hm : 0 < m)
    (b : Nat) (words : EntropyVector.Words (2*b+1)) : Option ℚ :=
  seededEvaluate b point.samples point.field_horizon (Residue.expand hm profile.values) words

def Checkpoint.radius {m : Nat} {input : Fin m → Input.Number}
    {profile : Numeric.InputProfile input} (point : Checkpoint profile) : ℚ :=
  threshold profile point.setup point.epsilon

def selectSign {J : Nat} (output : Fin J → Option ℚ) (radius : Fin J → ℚ) :
    List (Fin J) → Option (Fin J × ℚ)
  | [] => none
  | i :: rest => match output i with
    | none => selectSign output radius rest
    | some q => if radius i < |q| then some (i, q) else selectSign output radius rest

/-- Stop at the first predeclared checkpoint whose interval excludes zero.
The decision uses only the native estimate and its reported radius. -/
def stopSign {J : Nat} (output : Fin J → Option ℚ) (radius : Fin J → ℚ) :
    Option (Fin J × ℚ) :=
  selectSign output radius (List.finRange J)

structure SignRun (J : Nat) where
  observations : List (Fin J × Option ℚ)
  selected : Option (Fin J × ℚ)

/-- Evaluate each visited checkpoint once and return immediately on the first
exclusion. Later checkpoints are not evaluated. -/
def runSign {J : Nat} (output : Fin J → Option ℚ) (radius : Fin J → ℚ) :
    List (Fin J) → SignRun J
  | [] => ⟨[], none⟩
  | i :: rest =>
    let observation := output i
    match observation with
    | some q =>
      if radius i < |q| then ⟨[(i, observation)], some (i, q)⟩
      else
        let later := runSign output radius rest
        ⟨(i, observation) :: later.observations, later.selected⟩
    | none =>
      let later := runSign output radius rest
      ⟨(i, observation) :: later.observations, later.selected⟩

theorem runSign_selected {J : Nat} (output : Fin J → Option ℚ) (radius : Fin J → ℚ)
    (indices : List (Fin J)) :
    (runSign output radius indices).selected = selectSign output radius indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    cases ho : output i with
    | none => simpa only [runSign, selectSign, ho] using ih
    | some q =>
      by_cases h : radius i < |q|
      · simp only [runSign, selectSign, ho, h, ↓reduceIte]
      · simpa only [runSign, selectSign, ho, h, ↓reduceIte] using ih

theorem selectSign_sound {J : Nat} (output : Fin J → Option ℚ) (radius : Fin J → ℚ)
    (indices : List (Fin J)) (i : Fin J) (q : ℚ)
    (h : selectSign output radius indices = some (i, q)) :
    output i = some q ∧ radius i < |q| := by
  induction indices with
  | nil => simp [selectSign] at h
  | cons j rest ih =>
    cases ho : output j with
    | none => exact ih (by simpa [selectSign, ho] using h)
    | some value =>
      by_cases hr : radius j < |value|
      · simp only [selectSign, ho, hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨ho, hr⟩
      · exact ih (by simpa [selectSign, ho, hr] using h)

theorem stopSign_sound {J : Nat} (output : Fin J → Option ℚ) (radius : Fin J → ℚ)
    (i : Fin J) (q : ℚ) (h : stopSign output radius = some (i, q)) :
    output i = some q ∧ radius i < |q| :=
  selectSign_sound output radius (List.finRange J) i q h

/-- All the intervals cover simultaneously except on at most `J * (8/9)^B`
of the whole uniform word-vector law. The checkpoint grid, input profile and
precisions are fixed before the random words are observed. -/
theorem grid_bound {m J : Nat} (hm : 0 < m) (input : Fin m → Input.Number)
    (profile : Numeric.InputProfile input) (grid : Fin J → Checkpoint profile) (b : Nat) :
    (EntropyVector.seedProgram (2*b+1)).law.toOuterMeasure {words | ∃ i : Fin J,
      Seed64.supported (fun q : ℚ => ((grid i).radius : ℝ) ≤
        |(q : ℝ) - (rationalPopulationMean (fun j => (input j).rational) : ℝ)|)
        ((grid i).output hm b words)} ≤
      (J : ENNReal) * ENNReal.ofReal ((((8/9 : ℚ)^(2*b+1)) : ℚ) : ℝ) := by
  let bad (i : Fin J) := {words | Seed64.supported (fun q : ℚ =>
    ((grid i).radius : ℝ) ≤ |(q : ℝ) -
      (rationalPopulationMean (fun j => (input j).rational) : ℝ)|)
    ((grid i).output hm b words)}
  have hb (i : Fin J) : (EntropyVector.seedProgram (2*b+1)).law.toOuterMeasure (bad i) ≤
      ENNReal.ofReal ((((8/9 : ℚ)^(2*b+1)) : ℚ) : ℝ) :=
    population_bound hm input profile (grid i).setup (grid i).field_horizon b
      (grid i).epsilon (grid i).epsilon_positive (grid i).precision_valid
  have he : {words | ∃ i : Fin J, Seed64.supported (fun q : ℚ =>
      ((grid i).radius : ℝ) ≤ |(q : ℝ) -
        (rationalPopulationMean (fun j => (input j).rational) : ℝ)|)
      ((grid i).output hm b words)} = ⋃ i : Fin J, bad i := by
    ext words
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, bad]
  rw [he]
  calc
    _ ≤ ∑ i : Fin J, (EntropyVector.seedProgram (2*b+1)).law.toOuterMeasure (bad i) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin J, ENNReal.ofReal ((((8/9 : ℚ)^(2*b+1)) : ℚ) : ℝ) :=
      Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp

/-- An interval selected by the actual stopping function has the same
simultaneous coverage guarantee. No population-mean oracle enters the rule. -/
theorem stopped_bound {m J : Nat} (hm : 0 < m) (input : Fin m → Input.Number)
    (profile : Numeric.InputProfile input) (grid : Fin J → Checkpoint profile) (b : Nat) :
    (EntropyVector.seedProgram (2*b+1)).law.toOuterMeasure {words | ∃ i q,
      stopSign (fun j => (grid j).output hm b words) (fun j => (grid j).radius) = some (i, q) ∧
      ((grid i).radius : ℝ) ≤
        |(q : ℝ) - (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤
      (J : ENNReal) * ENNReal.ofReal ((((8/9 : ℚ)^(2*b+1)) : ℚ) : ℝ) := by
  apply (OuterMeasure.mono _ (show _ ⊆ {words | ∃ i : Fin J,
      Seed64.supported (fun q : ℚ => ((grid i).radius : ℝ) ≤
        |(q : ℝ) - (rationalPopulationMean (fun j => (input j).rational) : ℝ)|)
        ((grid i).output hm b words)} from ?_)).trans (grid_bound hm input profile grid b)
  rintro words ⟨i, q, hs, he⟩
  refine ⟨i, ?_⟩
  rw [(stopSign_sound _ _ i q hs).1]
  exact he

theorem sign_error_implies_outside (q radius : ℚ) (mean : ℝ)
    (hexcludes : radius < |q|)
    (hwrong : (0 < (q : ℝ) ∧ mean ≤ 0) ∨ ((q : ℝ) < 0 ∧ 0 ≤ mean)) :
    (radius : ℝ) ≤ |(q : ℝ) - mean| := by
  have hr : (radius : ℝ) < |(q : ℝ)| := by exact_mod_cast hexcludes
  rcases hwrong with ⟨hq, hmean⟩ | ⟨hq, hmean⟩
  · rw [abs_of_pos hq] at hr
    rw [abs_of_nonneg (by linarith : 0 ≤ (q : ℝ) - mean)]
    linarith
  · rw [abs_of_neg hq] at hr
    rw [abs_of_nonpos (by linarith : (q : ℝ) - mean ≤ 0)]
    linarith

/-- The reported sign is incorrect, including a nonzero sign for a zero
population mean, only on the simultaneous interval error event. -/
theorem stopped_sign_bound {m J : Nat} (hm : 0 < m) (input : Fin m → Input.Number)
    (profile : Numeric.InputProfile input) (grid : Fin J → Checkpoint profile) (b : Nat) :
    (EntropyVector.seedProgram (2*b+1)).law.toOuterMeasure {words | ∃ i q,
      stopSign (fun j => (grid j).output hm b words) (fun j => (grid j).radius) = some (i, q) ∧
      ((0 < (q : ℝ) ∧ (rationalPopulationMean (fun j => (input j).rational) : ℝ) ≤ 0) ∨
        ((q : ℝ) < 0 ∧ 0 ≤ (rationalPopulationMean (fun j => (input j).rational) : ℝ)))} ≤
      (J : ENNReal) * ENNReal.ofReal ((((8/9 : ℚ)^(2*b+1)) : ℚ) : ℝ) := by
  apply (OuterMeasure.mono _ (show _ ⊆ {words | ∃ i q,
      stopSign (fun j => (grid j).output hm b words) (fun j => (grid j).radius) = some (i, q) ∧
      ((grid i).radius : ℝ) ≤ |(q : ℝ) -
        (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} from ?_)).trans
    (stopped_bound hm input profile grid b)
  rintro words ⟨i, q, hs, he⟩
  exact ⟨i, q, hs, sign_error_implies_outside q (grid i).radius _
    (stopSign_sound _ _ i q hs).2 he⟩

end Stochastic.NativeMedian
