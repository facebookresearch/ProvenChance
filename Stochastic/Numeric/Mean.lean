-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.Loop
public import Stochastic.Analysis.Numerical

@[expose] public section

namespace Stochastic.Numeric.Budget

open MeasureTheory
open scoped BigOperators ENNReal

/-- An exactly represented sample count. Construction checks the actual IEEE
conversion rather than assuming that arbitrary natural numbers fit binary64. -/
structure Count (n : Nat) where
  floating : Float
  decoding : Numeric.rationalValue floating = some (n : ℚ)

def Count.checked (n : Nat) : Option (Count n) :=
  let floating := n.toFloat
  match h : Numeric.rationalValue floating with
  | none => none
  | some q => if he : q = (n : ℚ) then some ⟨floating, by rw [h, he]⟩ else none

def Count.value {n : Nat} (count : Count n) : Value :=
  ⟨count.floating, n, count.decoding, 0, le_rfl⟩

def sumStep {m : Nat} (plan : Plan) (data : Fin m → Value)
    (state : Option Value) (i : Fin m) : Option Value :=
  state.bind (fun value => add plan value (data i))

def sumValue {m : Nat} (plan : Plan) (data : Fin m → Value) (n : Nat)
    (initial : Option Value) (indices : Fin n → Fin m) : Option Value :=
  Program.foldValues (sumStep plan data) n initial indices

@[simp] theorem sumValue_none {m : Nat} (plan : Plan) (data : Fin m → Value)
    (n : Nat) (indices : Fin n → Fin m) : sumValue plan data n none indices = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [sumValue, Program.foldValues, sumStep, Option.bind_none] using
      (ih (fun i => indices i.succ))

/-- Both the reference invariant and the radius bound follow the actual
chronological guarded additions. Failure is absorbing. -/
theorem sumValue_sound {m : Nat} (plan : Plan) (data : Fin m → Value)
    (exact : Fin m → ℝ) (hdata : ∀ i, (data i).Related (exact i))
    (r : ℚ) (hr : ∀ i, (data i).radius ≤ r) (n : Nat)
    (indices : Fin n → Fin m) (initial result : Value) (x : ℝ)
    (hx : initial.Related x) (h : sumValue plan data n (some initial) indices = some result) :
    result.Related (x+∑ i, exact (indices i)) ∧
      result.radius ≤ initial.radius+(n : ℚ)*(r+plan.allowance) := by
  induction n generalizing initial result x with
  | zero =>
      cases h
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero,
        zero_mul] using And.intro hx (le_refl initial.radius)
  | succ n ih =>
      change sumValue plan data n (add plan initial (data (indices 0)))
        (fun i => indices i.succ) = some result at h
      cases ha : add plan initial (data (indices 0)) with
      | none => rw [ha, sumValue_none] at h; contradiction
      | some next =>
          rw [ha] at h
          have hn := add_related plan initial (data (indices 0)) next x (exact (indices 0))
            hx (hdata _) ha
          obtain ⟨he, hb⟩ := ih (indices := fun i => indices i.succ) next result
            (x+exact (indices 0)) hn h
          have hs := (finish_sound plan _ _ _ _ next ha).2.1
          refine ⟨?_, ?_⟩
          · simpa only [Fin.sum_univ_succ, add_assoc] using he
          · rw [hs] at hb
            simp only [Nat.cast_add, Nat.cast_one]
            linarith [hr (indices 0)]

def finishMean (plan : Plan) (n : Nat) (hn : 0 < n) (count : Count n)
    (sum : Option Value) : Option Value :=
  sum.bind (fun value => divideExact plan value count.value (by
    change (n : ℚ) ≠ 0
    exact_mod_cast hn.ne'))

def meanValue {m : Nat} (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n)
    (count : Count n) (data : Fin m → Value) (indices : Fin n → Fin m) : Option Value :=
  finishMean divisionPlan n hn count (sumValue sumPlan data n (some zero) indices)

/-- Streaming IEEE execution with two budgets selected before execution.
The state contains no exact full-program trajectory. -/
def estimate (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n) (count : Count n)
    (m : Nat) (hm : 0 < m) (data : Fin m → Value) : Program (Option Value) :=
  (Program.foldSamples n (Program.uniform m hm) (sumStep sumPlan data) (some zero)).map
    (finishMean divisionPlan n hn count)

theorem estimate_eq (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n) (count : Count n)
    (m : Nat) (hm : 0 < m) (data : Fin m → Value) :
    estimate sumPlan divisionPlan n hn count m hm data =
      (Program.iid n (Program.uniform m hm)).map (meanValue sumPlan divisionPlan n hn count data) := by
  unfold estimate
  rw [Program.foldSamples_eq_map_iid, Program.map_comp]
  rfl

def meanRadius (sumPlan divisionPlan : Plan) (inputRadius : ℚ) : ℚ :=
  inputRadius+sumPlan.allowance+divisionPlan.allowance

theorem meanValue_sound {m : Nat} (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n)
    (count : Count n) (data : Fin m → Value) (exact : Fin m → ℝ)
    (hdata : ∀ i, (data i).Related (exact i)) (r : ℚ) (hr : ∀ i, (data i).radius ≤ r)
    (indices : Fin n → Fin m) (result : Value)
    (h : meanValue sumPlan divisionPlan n hn count data indices = some result) :
    result.Related (average exact indices) ∧ result.radius ≤ meanRadius sumPlan divisionPlan r := by
  obtain ⟨sum, hs, hf⟩ := Option.bind_eq_some_iff.mp h
  have hz : zero.Related (0 : ℝ) := by simp [Value.Related, zero]
  obtain ⟨he, hb⟩ := sumValue_sound sumPlan data exact hdata r hr n indices zero sum 0 hz hs
  have hdiv : count.value.represented ≠ 0 := by
    change (n : ℚ) ≠ 0
    exact_mod_cast hn.ne'
  have hm := divideExact_related divisionPlan sum count.value result
    (0+∑ i, exact (indices i)) hdiv he hf
  have hrad := (finish_sound divisionPlan _ _ _ _ result hf).2.1
  refine ⟨?_, ?_⟩
  · simpa only [Count.value, average, zero_add, Rat.cast_natCast] using hm
  · have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
    change sum.radius ≤ 0+(n : ℚ)*(r+sumPlan.allowance) at hb
    rw [hrad]
    change sum.radius/|(n : ℚ)|+divisionPlan.allowance ≤ _
    rw [abs_of_pos hnQ]
    unfold meanRadius
    have hquot := (div_le_iff₀ hnQ).mpr (by simpa only [zero_add, mul_comm] using hb)
    linarith

noncomputable def coupling (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n)
    (count : Count n) (m : Nat) (hm : 0 < m) (data : Fin m → Value) (exact : Fin m → ℝ) :
    Coupling (Probability.ofProgram (sampleMean MeanOps.real n hn m hm exact))
      (Probability.ofProgram (estimate sumPlan divisionPlan n hn count m hm data)) where
  joint := (Probability.ofProgram (Program.iid n (Program.uniform m hm))).map
    (fun indices => (average exact indices, meanValue sumPlan divisionPlan n hn count data indices))
    Measurable.of_discrete
  fst := by
    rw [Probability.map_measure, Measure.map_map measurable_fst Measurable.of_discrete]
    change _ = (sampleMean MeanOps.real n hn m hm exact).law.toMeasure
    rw [sampleMean_real_eq, Program.law_map]
    exact PMF.toMeasure_map _ _ Measurable.of_discrete
  snd := by
    rw [Probability.map_measure, Measure.map_map measurable_snd Measurable.of_discrete]
    change _ = (estimate sumPlan divisionPlan n hn count m hm data).law.toMeasure
    rw [estimate_eq, Program.law_map]
    exact PMF.toMeasure_map _ _ Measurable.of_discrete

theorem coupling_error {m : Nat} (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n)
    (count : Count n) (hm : 0 < m) (data : Fin m → Value) (exact : Fin m → ℝ)
    (hdata : ∀ i, (data i).Related (exact i)) (r : ℚ) (hr : ∀ i, (data i).radius ≤ r) :
    ∀ᵐ xy ∂(coupling sumPlan divisionPlan n hn count m hm data exact).joint.measure,
      ∀ result : Value, xy.2 = some result →
        |(result.represented : ℝ)-xy.1| ≤ (meanRadius sumPlan divisionPlan r : ℝ) := by
  change ∀ᵐ xy ∂(Program.iid n (Program.uniform m hm)).law.toMeasure.map
    (fun indices => (average exact indices, meanValue sumPlan divisionPlan n hn count data indices)),
    ∀ result : Value, xy.2 = some result → _
  rw [ae_map_iff Measurable.of_discrete.aemeasurable (Analysis.measurable_error_relation _)]
  exact Filter.Eventually.of_forall (fun indices result h =>
    (meanValue_sound sumPlan divisionPlan n hn count data exact hdata r hr indices result h).1.trans
      (by exact_mod_cast (meanValue_sound sumPlan divisionPlan n hn count data exact hdata r hr
        indices result h).2))

/-- The interval width is fixed before the sample is drawn. The guarantee
counts successful outputs without conditioning away numerical failures. -/
theorem chebyshev {m : Nat} (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n)
    (count : Count n) (hm : 0 < m) (data : Fin m → Value) (exact : Fin m → ℝ)
    (hdata : ∀ i, (data i).Related (exact i)) (r : ℚ) (hr : ∀ i, (data i).radius ≤ r)
    (ε : ℝ) (hε : 0 < ε) :
    (estimate sumPlan divisionPlan n hn count m hm data).law.toMeasure
      {value | Analysis.bad (populationMean exact) ε (meanRadius sumPlan divisionPlan r) value} ≤
      ENNReal.ofReal (populationVariance exact/((n : ℝ)*ε^2)) :=
  (Analysis.deviation_transfer (coupling sumPlan divisionPlan n hn count m hm data exact)
    (populationMean exact) ε (meanRadius sumPlan divisionPlan r)
    (coupling_error sumPlan divisionPlan n hn count hm data exact hdata r hr)).trans
      (sampleMean_chebyshev n hn m hm exact ε hε)

theorem hoeffding {m : Nat} (sumPlan divisionPlan : Plan) (n : Nat) (hn : 0 < n)
    (count : Count n) (hm : 0 < m) (data : Fin m → Value) (exact : Fin m → ℝ)
    (hdata : ∀ i, (data i).Related (exact i)) (r : ℚ) (hr : ∀ i, (data i).radius ≤ r)
    (a b : ℝ) (hbounds : ∀ i, exact i ∈ Set.Icc a b)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (estimate sumPlan divisionPlan n hn count m hm data).law.toMeasure
      {value | Analysis.bad (populationMean exact) ε (meanRadius sumPlan divisionPlan r) value} ≤
      ENNReal.ofReal (2*Real.exp (-ε^2/(2*((‖b-a‖₊/2)^2/(n : ℝ))))) :=
  (Analysis.deviation_transfer (coupling sumPlan divisionPlan n hn count m hm data exact)
    (populationMean exact) ε (meanRadius sumPlan divisionPlan r)
    (coupling_error sumPlan divisionPlan n hn count hm data exact hdata r hr)).trans
      (sampleMean_hoeffding n hn m hm exact a b hbounds ε hε)

end Stochastic.Numeric.Budget
