-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.FiniteMean
public import Stochastic.Randomness.CounterLoop
public import Stochastic.SGD.Stopping

@[expose] public section

namespace Stochastic.FiniteSGD

open MeasureTheory
open scoped BigOperators ENNReal

variable {p : Nat} [Fact p.Prime]

def fixed {α : Type*} (ops : GradientOps α) (n : Nat) (hnp : n ≤ p)
    (m : Nat) (hm : 0 < m) (data : Fin m → α) (initial : α)
    (pair : Fin p × Fin p) : α :=
  (CounterLoop.fold (SGD.step ops (Residue.expand hm data)) pair n 0
    (by simpa only [Nat.zero_add] using hnp) (0, initial)).2

theorem fixed_hom {α β : Type*} (source : GradientOps α) (target : GradientOps β)
    (f : α → β) (hom : GradientOps.Hom source target f) (n : Nat) (hnp : n ≤ p)
    (m : Nat) (hm : 0 < m) (data : Fin m → α) (initial : α)
    (pair : Fin p × Fin p) :
    f (fixed source n hnp m hm data initial pair) =
      fixed target n hnp m hm (f ∘ data) (f initial) pair := by
  let project : Nat × α → Nat × β := fun state => (state.1, f state.2)
  have hstep (state : Nat × α) (i : Fin p) :
      project (SGD.step source (Residue.expand hm data) state i) =
        SGD.step target (Residue.expand hm (f ∘ data)) (project state) i := by
    simp only [project, SGD.step, hom.map_sub, hom.map_divide]
    rfl
  have h := CounterLoop.fold_hom _ _ project hstep pair n 0
    (by simpa only [Nat.zero_add] using hnp) (0, initial)
  exact congrArg Prod.snd h

theorem fixed_rational_mean (n : Nat) (hn : 0 < n) (hnp : n ≤ p)
    (m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (initial : ℚ)
    (pair : Fin p × Fin p) :
    fixed GradientOps.rational n hnp m hm data initial pair =
      PairwiseGenerator.evaluate MeanOps.rational n hnp (Residue.expand hm data) pair := by
  rw [fixed, CounterLoop.fold_eq]
  rw [GradientOps.rational, SGD.fold_field_eq_mean _ n hn]
  rw [PairwiseGenerator.evaluate_eq]
  simp only [MeanOps.rational, SGD.fold_add_sum, zero_add]
  rfl

def reference (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial : ℚ) (seed : UInt64) : ℚ :=
  Seed64.resolve (rationalPopulationMean data)
    (fixed GradientOps.rational n hnp m hm data initial) (Seed64.extract seed)

theorem reference_mean (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime)
    (m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (initial : ℚ) (seed : UInt64) :
    reference n hnp m hm data initial seed = FiniteMean.reference n hnp m hm data seed := by
  unfold reference FiniteMean.reference
  apply Seed64.resolve_congr
  · rfl
  · intro pair
    exact fixed_rational_mean n hn hnp m hm data initial pair

def evaluate (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (seed : UInt64) : Numeric.Total :=
  Seed64.resolve (.exact (rationalPopulationMean (fun i => (data i).rational)))
    (fun pair => Numeric.total (fixed GradientOps.audited n hnp m hm data initial pair)) (Seed64.extract seed)

theorem evaluate_reference (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime)
    (m : Nat) (hm : 0 < m) (data : Fin m → Input.Number) (initial : Input.Number) (seed : UInt64) :
    (evaluate n hnp m hm data initial seed).reference =
      FiniteMean.reference n hnp m hm (fun i => (data i).rational) seed := by
  have href : (evaluate n hnp m hm data initial seed).reference =
      reference n hnp m hm (fun i => (data i).rational) initial.rational seed := by
    unfold evaluate reference
    rw [Seed64.resolve_map Numeric.Total.reference]
    apply Seed64.resolve_congr
    · rfl
    · intro pair
      rw [Numeric.total_reference, fixed_hom GradientOps.audited GradientOps.rational
        Input.Number.rational GradientOps.audited_rational_hom]
      rfl
  exact href.trans (reference_mean n hn hnp m hm _ initial.rational seed)

theorem evaluate_bound (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime)
    (m : Nat) (hm : 0 < m) (data : Fin m → Input.Number) (initial : Input.Number)
    (ε : ℚ) (hε : 0 < ε) :
    SplitMix.seedProgram.law.toOuterMeasure {seed |
      Numeric.Total.bad (rationalPopulationMean (fun i => (data i).rational))
        (ε + FiniteMean.bias m hm (fun i => (data i).rational))
        (evaluate n hnp m hm data initial seed)} ≤
      ENNReal.ofReal (FiniteMean.probabilityBound n m hm (fun i => (data i).rational) ε : ℝ) := by
  exact Numeric.statistical_bound SplitMix.seedProgram.law (evaluate n hnp m hm data initial)
    (FiniteMean.reference n hnp m hm (fun i => (data i).rational)) _ _ _
    (evaluate_reference n hn hnp m hm data initial)
    (FiniteMean.reference_bound n hn hnp m hm _ ε hε)

structure StoppedResult where
  result : Numeric.Total
  steps : Nat
  halted : Bool

/-- A deterministic affine counter stream with an exact stopping predicate.
The data mean is evaluated once, before the scan starts. -/
def scanReference (n : Nat) (hnp : n ≤ p) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial tolerance : ℚ) (pair : Fin p × Fin p) : Stopped (Nat × ℚ) :=
  let center := rationalPopulationMean data
  CounterLoop.scan (SGD.step GradientOps.rational (Residue.expand hm data))
    (SGD.within center tolerance) pair n 0 (by simpa only [Nat.zero_add] using hnp) (0, initial)

def scanAudited (n : Nat) (hnp : n ≤ p) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (tolerance : ℚ)
    (pair : Fin p × Fin p) : StoppedResult :=
  let center := rationalPopulationMean (fun i => (data i).rational)
  let stopped := CounterLoop.scan (SGD.step GradientOps.audited (Residue.expand hm data))
    (fun state => SGD.within center tolerance (state.1, state.2.rational))
    pair n 0 (by simpa only [Nat.zero_add] using hnp) (0, initial)
  ⟨Numeric.total stopped.value.2, stopped.steps, stopped.halted⟩

theorem scanAudited_reference (n : Nat) (hnp : n ≤ p) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (tolerance : ℚ)
    (pair : Fin p × Fin p) :
    (scanAudited n hnp m hm data initial tolerance pair).result.reference =
        (scanReference n hnp m hm (fun i => (data i).rational) initial.rational tolerance pair).value.2 ∧
      (scanAudited n hnp m hm data initial tolerance pair).steps =
        (scanReference n hnp m hm (fun i => (data i).rational) initial.rational tolerance pair).steps ∧
      (scanAudited n hnp m hm data initial tolerance pair).halted =
        (scanReference n hnp m hm (fun i => (data i).rational) initial.rational tolerance pair).halted := by
  unfold scanAudited scanReference
  let project : Nat × Input.Number → Nat × ℚ := fun state => (state.1, state.2.rational)
  have hstep (state : Nat × Input.Number) (i : Fin p) :
      project (SGD.step GradientOps.audited (Residue.expand hm data) state i) =
        SGD.step GradientOps.rational (Residue.expand hm (fun j => (data j).rational)) (project state) i := rfl
  have hdone (state : Nat × Input.Number) :
      SGD.within (rationalPopulationMean (fun i => (data i).rational)) tolerance (state.1, state.2.rational) =
        SGD.within (rationalPopulationMean (fun i => (data i).rational)) tolerance (project state) := rfl
  have h := CounterLoop.scan_hom _ _ _ _ project hstep hdone pair n 0
    (by simpa only [Nat.zero_add] using hnp) (0, initial)
  constructor
  · rw [Numeric.total_reference]
    exact congrArg (fun r : Stopped (Nat × ℚ) => r.value.2) h
  · exact ⟨congrArg Stopped.steps h, congrArg Stopped.halted h⟩

theorem scanReference_halted (n : Nat) (hnp : n ≤ p) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial tolerance : ℚ) (pair : Fin p × Fin p)
    (h : (scanReference n hnp m hm data initial tolerance pair).halted = true) :
    |(scanReference n hnp m hm data initial tolerance pair).value.2 - rationalPopulationMean data| < tolerance := by
  unfold scanReference at h ⊢
  have hd := CounterLoop.scan_halted _ _ pair n 0 _ (0, initial) h
  exact (of_decide_eq_true hd).2

theorem scanReference_steps (n : Nat) (hnp : n ≤ p) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial tolerance : ℚ) (pair : Fin p × Fin p) :
    (scanReference n hnp m hm data initial tolerance pair).steps ≤ n := by
  exact CounterLoop.scan_steps _ _ pair n 0 _ (0, initial)

theorem scanReference_timeout_bad (n : Nat) (hn : 0 < n) (hnp : n ≤ p)
    (m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (initial tolerance : ℚ)
    (pair : Fin p × Fin p)
    (h : (scanReference n hnp m hm data initial tolerance pair).halted = false) :
    tolerance ≤ |PairwiseGenerator.evaluate MeanOps.rational n hnp (Residue.expand hm data) pair -
      rationalPopulationMean data| := by
  unfold scanReference at h
  have hd := CounterLoop.scan_timeout _ _ pair n 0 _ (0, initial) h
  have hc : (CounterLoop.fold (SGD.step GradientOps.rational (Residue.expand hm data))
      pair n 0 (by simpa only [Nat.zero_add] using hnp) (0, initial)).1 = n := by
    rw [CounterLoop.fold_eq]
    simpa only [Nat.zero_add] using SGD.fold_count GradientOps.rational
      (Residue.expand hm data) n (0, initial)
      (fun i => PairwiseGenerator.index pair ⟨0 + i.val, by omega⟩)
  have hnot : ¬ (0 < (CounterLoop.fold (SGD.step GradientOps.rational (Residue.expand hm data))
      pair n 0 (by simpa only [Nat.zero_add] using hnp) (0, initial)).1 ∧
      |(CounterLoop.fold (SGD.step GradientOps.rational (Residue.expand hm data))
        pair n 0 (by simpa only [Nat.zero_add] using hnp) (0, initial)).2 - rationalPopulationMean data| < tolerance) := by
    simpa only [SGD.within, decide_eq_false_iff_not] using hd
  have hcount : 0 < (CounterLoop.fold (SGD.step GradientOps.rational (Residue.expand hm data))
      pair n 0 (by simpa only [Nat.zero_add] using hnp) (0, initial)).1 := by rw [hc]; exact hn
  have hlarge := le_of_not_gt (fun hsmall => hnot ⟨hcount, hsmall⟩)
  change tolerance ≤ |fixed GradientOps.rational n hnp m hm data initial pair - rationalPopulationMean data|
    at hlarge
  rw [fixed_rational_mean n hn hnp m hm data initial pair] at hlarge
  exact hlarge

def referenceUntil (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial tolerance : ℚ) (seed : UInt64) : Stopped (Nat × ℚ) :=
  Seed64.resolve ⟨(0, rationalPopulationMean data), 0, true⟩
    (scanReference n hnp m hm data initial tolerance) (Seed64.extract seed)

def evaluateUntil (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (tolerance : ℚ)
    (seed : UInt64) : StoppedResult :=
  Seed64.resolve ⟨.exact (rationalPopulationMean (fun i => (data i).rational)), 0, true⟩
    (scanAudited n hnp m hm data initial tolerance) (Seed64.extract seed)

theorem until_reference (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (tolerance : ℚ) (seed : UInt64) :
    (evaluateUntil n hnp m hm data initial tolerance seed).result.reference =
        (referenceUntil n hnp m hm (fun i => (data i).rational) initial.rational tolerance seed).value.2 ∧
      (evaluateUntil n hnp m hm data initial tolerance seed).steps =
        (referenceUntil n hnp m hm (fun i => (data i).rational) initial.rational tolerance seed).steps ∧
      (evaluateUntil n hnp m hm data initial tolerance seed).halted =
        (referenceUntil n hnp m hm (fun i => (data i).rational) initial.rational tolerance seed).halted := by
  exact Seed64.resolve_relation (fun (actual : StoppedResult) (expected : Stopped (Nat × ℚ)) =>
    actual.result.reference = expected.value.2 ∧ actual.steps = expected.steps ∧ actual.halted = expected.halted)
    ⟨.exact (rationalPopulationMean (fun i => (data i).rational)), 0, true⟩
    ⟨(0, rationalPopulationMean (fun i => (data i).rational)), 0, true⟩
    (scanAudited n hnp m hm data initial tolerance)
    (scanReference n hnp m hm (fun i => (data i).rational) initial.rational tolerance)
    (Seed64.extract seed) ⟨rfl, rfl, rfl⟩ (scanAudited_reference n hnp m hm data initial tolerance)

theorem referenceUntil_halted (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial tolerance : ℚ) (ht : 0 < tolerance) (seed : UInt64)
    (h : (referenceUntil n hnp m hm data initial tolerance seed).halted = true) :
    |(referenceUntil n hnp m hm data initial tolerance seed).value.2 - rationalPopulationMean data| < tolerance := by
  have hp := Seed64.resolve_property (fun result : Stopped (Nat × ℚ) => result.halted = true →
    |result.value.2 - rationalPopulationMean data| < tolerance)
    ⟨(0, rationalPopulationMean data), 0, true⟩ (scanReference n hnp m hm data initial tolerance)
    (Seed64.extract seed) (by intro _; simpa only [sub_self, abs_zero] using ht)
    (fun pair => scanReference_halted n hnp m hm data initial tolerance pair)
  exact hp h

theorem until_halted (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (tolerance : ℚ) (ht : 0 < tolerance)
    (seed : UInt64) (h : (evaluateUntil n hnp m hm data initial tolerance seed).halted = true) :
    |(evaluateUntil n hnp m hm data initial tolerance seed).result.represented -
      rationalPopulationMean (fun i => (data i).rational)| <
        tolerance + (evaluateUntil n hnp m hm data initial tolerance seed).result.radius := by
  have hp := until_reference n hnp m hm data initial tolerance seed
  have hr := referenceUntil_halted n hnp m hm (fun i => (data i).rational)
    initial.rational tolerance ht seed (hp.2.2.symm.trans h)
  apply (evaluateUntil n hnp m hm data initial tolerance seed).result.within
  exact (congrArg (fun value => |value - rationalPopulationMean (fun i => (data i).rational)| < tolerance)
    hp.1).mpr hr

theorem referenceUntil_steps (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial tolerance : ℚ) (seed : UInt64) :
    (referenceUntil n hnp m hm data initial tolerance seed).steps ≤ n := by
  exact Seed64.resolve_property (fun result : Stopped (Nat × ℚ) => result.steps ≤ n)
    ⟨(0, rationalPopulationMean data), 0, true⟩ (scanReference n hnp m hm data initial tolerance)
    (Seed64.extract seed) (Nat.zero_le n) (scanReference_steps n hnp m hm data initial tolerance)

theorem until_steps (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (tolerance : ℚ) (seed : UInt64) :
    (evaluateUntil n hnp m hm data initial tolerance seed).steps ≤ n :=
  (until_reference n hnp m hm data initial tolerance seed).2.1.le.trans
    (referenceUntil_steps n hnp m hm _ initial.rational tolerance seed)

theorem timeout_bad (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime)
    (m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (initial tolerance : ℚ) (seed : UInt64)
    (h : (referenceUntil n hnp m hm data initial tolerance seed).halted = false) :
    tolerance ≤ |FiniteMean.reference n hnp m hm data seed - rationalPopulationMean data| := by
  have hp := Seed64.resolve_relation (fun (stopped : Stopped (Nat × ℚ)) (value : ℚ) =>
    stopped.halted = false → tolerance ≤ |value - rationalPopulationMean data|)
    ⟨(0, rationalPopulationMean data), 0, true⟩ (rationalPopulationMean data)
    (scanReference n hnp m hm data initial tolerance)
    (PairwiseGenerator.evaluate MeanOps.rational n hnp (Residue.expand hm data)) (Seed64.extract seed)
    (by intro hf; change true = false at hf; contradiction)
    (fun pair => scanReference_timeout_bad n hn hnp m hm data initial tolerance pair)
  exact hp h

def timeoutBound (n m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (tolerance : ℚ) : ℚ :=
  if FiniteMean.bias m hm data < tolerance then
    FiniteMean.probabilityBound n m hm data (tolerance - FiniteMean.bias m hm data)
  else 1

theorem timeoutBound_nonneg (n m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (tolerance : ℚ) :
    0 ≤ timeoutBound n m hm data tolerance := by
  unfold timeoutBound
  split_ifs
  · exact FiniteMean.probabilityBound_nonneg _ _ _ _ _
  · norm_num

theorem timeout_bound (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime)
    (m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (initial tolerance : ℚ) :
    SplitMix.seedProgram.law.toOuterMeasure
        {seed | (referenceUntil n hnp m hm data initial tolerance seed).halted = false} ≤
      ENNReal.ofReal (timeoutBound n m hm data tolerance : ℝ) := by
  by_cases hb : FiniteMean.bias m hm data < tolerance
  · simp only [timeoutBound, hb, ite_true]
    apply (OuterMeasure.mono _ ?_).trans
      (FiniteMean.reference_bound n hn hnp m hm data
        (tolerance - FiniteMean.bias m hm data) (sub_pos.mpr hb))
    intro seed hseed
    change tolerance - FiniteMean.bias m hm data + FiniteMean.bias m hm data ≤ _
    rw [sub_add_cancel]
    exact timeout_bad n hn hnp m hm data initial tolerance seed hseed
  · simp only [timeoutBound, hb, ite_false, Rat.cast_one, ENNReal.ofReal_one]
    apply le_trans (OuterMeasure.mono _ (Set.subset_univ _))
    exact le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))

theorem until_timeout_bound (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime)
    (m : Nat) (hm : 0 < m) (data : Fin m → Input.Number) (initial : Input.Number) (tolerance : ℚ) :
    SplitMix.seedProgram.law.toOuterMeasure
        {seed | (evaluateUntil n hnp m hm data initial tolerance seed).halted = false} ≤
      ENNReal.ofReal (timeoutBound n m hm (fun i => (data i).rational) tolerance : ℝ) := by
  apply (OuterMeasure.mono _ ?_).trans
    (timeout_bound n hn hnp m hm (fun i => (data i).rational) initial.rational tolerance)
  intro seed hseed
  exact (until_reference n hnp m hm data initial tolerance seed).2.2.symm.trans hseed

end Stochastic.FiniteSGD
