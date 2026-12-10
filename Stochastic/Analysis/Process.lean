-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Tape
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Martingale.OptionalStopping

@[expose] public section

namespace Stochastic.IIDProcess

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

variable {α : Type*} [MeasurableSpace α]

theorem observation_integrable (p : Probability α) (f : α → ℝ)
    (hf : Measurable f) (hi : Integrable f p.measure) (n : Nat) :
    Integrable (fun tape : Nat → α => f (tape n)) (Tape.law p) :=
  ((measurePreserving_eval_infinitePi (fun _ => p.measure) n).integrable_comp
    hf.stronglyMeasurable.aestronglyMeasurable).mpr hi

theorem observation_expectation (p : Probability α) (f : α → ℝ) (hf : Measurable f) (n : Nat) :
    (∫ tape, f (tape n) ∂Tape.law p) = ∫ x, f x ∂p.measure := by
  rw [← Tape.coordinate_law p n,
    integral_map (measurable_pi_apply n).aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]

noncomputable def centeredSum (p : Probability α) (f : α → ℝ) (n : Nat) (tape : Nat → α) : ℝ :=
  ∑ i ∈ Finset.range n, (f (tape i) - ∫ x, f x ∂p.measure)

theorem centeredSum_adapted (p : Probability α) (f : α → ℝ) (hf : Measurable f) :
    StronglyAdapted Tape.history (centeredSum p f) := by
  intro n
  apply Measurable.stronglyMeasurable
  apply Finset.measurable_sum
  intro i hi
  have hr : Measurable[Tape.history n] ((Finset.range n).restrict : (Nat → α) → _) :=
    comap_measurable _
  exact ((hf.comp (measurable_pi_apply (⟨i, hi⟩ : Finset.range n))).comp hr).sub_const _

theorem centeredSum_integrable (p : Probability α) (f : α → ℝ)
    (hf : Measurable f) (hi : Integrable f p.measure) (n : Nat) :
    Integrable (centeredSum p f n) (Tape.law p) :=
  integrable_finsetSum _ (fun i _ => (observation_integrable p f hf hi i).sub (integrable_const _))

theorem fresh_centered (p : Probability α) (f : α → ℝ)
    (hf : Measurable f) (hi : Integrable f p.measure) (n : Nat) :
    (Tape.law p)[fun tape => f (tape n) - ∫ x, f x ∂p.measure | Tape.history n] =ᵐ[Tape.law p] 0 := by
  have h := Tape.fresh_condExp p n (fun x => f x - ∫ y, f y ∂p.measure) (hf.sub_const _)
  have hz : (∫ x, (f x - ∫ y, f y ∂p.measure) ∂p.measure) = 0 := by
    rw [integral_sub hi (integrable_const _)]
    simp
  simpa only [hz, Pi.zero_def] using h

/-- The accumulated sampling noise is a martingale for the extracted history. -/
theorem centeredSum_martingale (p : Probability α) (f : α → ℝ)
    (hf : Measurable f) (hi : Integrable f p.measure) :
    Martingale (centeredSum p f) Tape.history (Tape.law p) := by
  apply martingale_of_condExp_sub_eq_zero_nat (centeredSum_adapted p f hf)
    (centeredSum_integrable p f hf hi)
  intro n
  have heq : centeredSum p f (n+1) - centeredSum p f n =
      fun tape => f (tape n) - ∫ x, f x ∂p.measure := by
    funext tape
    simp only [Pi.sub_apply, centeredSum, Finset.sum_range_succ]
    ring
  rw [heq]
  exact fresh_centered p f hf hi n

/-- All finite averages live on one probability space, so this is an
almost-sure theorem, rather than convergence of a sequence of separate laws. -/
theorem strong_law (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    (hi : Integrable f p.measure) :
    ∀ᵐ tape ∂Tape.law p, Tendsto
      (fun n : Nat => (∑ i ∈ Finset.range n, f (tape i)) / (n : ℝ)) atTop
      (𝓝 (∫ x, f x ∂p.measure)) := by
  have hid (i : Nat) : IdentDistrib (fun tape : Nat → α => tape i)
      (fun tape : Nat → α => tape 0) (Tape.law p) (Tape.law p) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (Tape.coordinate_law p i).trans (Tape.coordinate_law p 0).symm⟩
  have h := strong_law_ae_real (fun i (tape : Nat → α) => f (tape i))
    (observation_integrable p f hf hi 0)
    (fun i j hij => ((Tape.independent p).indepFun hij).comp hf hf)
    (fun i => (hid i).comp hf)
  simpa only [observation_expectation p f hf 0] using h

/-- Optional stopping is valid for bounded stopping times. It is never applied
to an arbitrary unbounded time merely because the time is almost surely finite. -/
theorem bounded_stopping_expectation (p : Probability α) (f : α → ℝ)
    (hf : Measurable f) (hi : Integrable f p.measure)
    (τ : (Nat → α) → WithTop Nat) (hτ : IsStoppingTime Tape.history τ)
    (N : Nat) (hN : ∀ tape, τ tape ≤ N) :
    (∫ tape, stoppedValue (centeredSum p f) τ tape ∂Tape.law p) = 0 := by
  have hm := centeredSum_martingale p f hf hi
  have hzero := isStoppingTime_const (Tape.history (α := α)) (0 : Nat)
  have hle : (fun _ : Nat → α => (0 : WithTop Nat)) ≤ τ := fun _ => bot_le
  have hp := hm.submartingale.expected_stoppedValue_mono hzero hτ hle hN
  have hn := hm.neg.submartingale.expected_stoppedValue_mono hzero hτ hle hN
  have hp' : 0 ≤ ∫ tape, stoppedValue (centeredSum p f) τ tape ∂Tape.law p := by
    simpa [stoppedValue, centeredSum] using hp
  have hneg (σ : (Nat → α) → WithTop Nat) :
      (∫ tape, stoppedValue (-centeredSum p f) σ tape ∂Tape.law p) =
        -(∫ tape, stoppedValue (centeredSum p f) σ tape ∂Tape.law p) := by
    rw [stoppedValue_neg]
    exact integral_neg (fun tape => stoppedValue (centeredSum p f) σ tape)
  have hn2 : -(∫ tape, stoppedValue (centeredSum p f)
        (fun _ => ((0 : Nat) : WithTop Nat)) tape ∂Tape.law p) ≤
      -(∫ tape, stoppedValue (centeredSum p f) τ tape ∂Tape.law p) := calc
    _ = _ := (hneg _).symm
    _ ≤ _ := hn
    _ = _ := hneg τ
  have hn' : 0 ≤ -(∫ tape, stoppedValue (centeredSum p f) τ tape ∂Tape.law p) := by
    simpa [stoppedValue, centeredSum] using hn2
  linarith

end Stochastic.IIDProcess
