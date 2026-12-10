-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.SGD
public import Stochastic.Analysis.Process
public import Stochastic.Dependency.Conditional
public import Mathlib.Probability.Process.HittingTime

@[expose] public section

namespace Stochastic.SGD

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

noncomputable def samplingLaw (m : Nat) (hm : 0 < m) : Probability (Fin m) :=
  Probability.ofProgram (Program.uniform m hm)

@[simp] theorem samplingLaw_measure (m : Nat) (hm : 0 < m) :
    (samplingLaw m hm).measure = (uniformLaw m hm).toMeasure := by
  change (Program.uniform m hm).law.toMeasure = _
  rw [Program.law_uniform]

noncomputable def process {m : Nat} (data : Fin m → ℝ) (initial : ℝ)
    (n : Nat) (tape : Nat → Fin m) : ℝ :=
  (Program.foldValues (step GradientOps.real data) n (0, initial) (Tape.take n tape)).2

/-- Provenance of the adaptive state contains the samples already consumed. -/
noncomputable def stateValue {m : Nat} (data : Fin m → ℝ) (initial : ℝ) (n : Nat) :
    DependentValue (Fin m) ℝ where
  sites := Finset.range n
  evaluate values := (Program.foldValues (step GradientOps.real data) n (0, initial)
    (fun i : Fin n => values ⟨i, Finset.mem_range.mpr i.isLt⟩)).2
  measurable_evaluate := Measurable.of_discrete

@[simp] theorem stateValue_sites {m : Nat} (data : Fin m → ℝ) (initial : ℝ) (n : Nat) :
    (stateValue data initial n).sites = Finset.range n := rfl

theorem stateValue_eq_prefix {m : Nat} (data : Fin m → ℝ) (initial : ℝ) (n : Nat) :
    stateValue data initial n = DependentValue.prefixValue n
      (fun values => (Program.foldValues (step GradientOps.real data) n (0, initial) values).2)
      Measurable.of_discrete := rfl

theorem stateValue_realize {m : Nat} (data : Fin m → ℝ) (initial : ℝ) (n : Nat) :
    (stateValue data initial n).realize = process data initial n := rfl

theorem process_adapted {m : Nat} (data : Fin m → ℝ) (initial : ℝ) :
    StronglyAdapted Tape.history (process data initial) := by
  intro n
  rw [← stateValue_realize, stateValue_eq_prefix]
  exact (Tape.measurable_prefixValue _ _ _).stronglyMeasurable

/-- A symbolic fresh-noise goal is discharged from the actual adaptive
state's footprint. The same history supports `gradient_unbiased` below. -/
theorem state_fresh_independent {m : Nat} (hm : 0 < m) (data : Fin m → ℝ)
    (initial : ℝ) (n : Nat) :
    IndepFun (process data initial n) (fun tape => tape n) (Tape.law (samplingLaw m hm)) := by
  rw [← stateValue_realize]
  change IndepFun (stateValue data initial n).realize (DependentValue.sample n).realize
    (Measure.infinitePi (fun _ => (samplingLaw m hm).measure))
  stoch_independence

@[fun_prop] theorem process_measurable {m : Nat} (data : Fin m → ℝ) (initial : ℝ) (n : Nat) :
    Measurable (process data initial n) :=
  ((process_adapted data initial n).measurable).mono (Tape.history.le n) le_rfl

/-- The infinite process's finite observation is the executable program law. -/
theorem process_law {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) (initial : ℝ) (n : Nat) :
    (Tape.law (samplingLaw m hm)).map (process data initial n) =
      (estimate GradientOps.real n m hm data initial).law.toMeasure := by
  let f : (Fin n → Fin m) → ℝ :=
    fun indices => (Program.foldValues (step GradientOps.real data) n (0, initial) indices).2
  have hf : Measurable f := Measurable.of_discrete
  rw [estimate, Program.foldSamples_eq_map_iid, Program.map_comp, Program.law_map]
  change (Tape.law (samplingLaw m hm)).map (f ∘ Tape.take n) =
    ((Program.iid n (Program.uniform m hm)).law.map f).toMeasure
  rw [← PMF.toMeasure_map f _ hf,
    ← Measure.map_map hf (Tape.measurable_prefix n)]
  rw [samplingLaw, Tape.program_prefix_law]

theorem process_integrable {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) (initial : ℝ) (n : Nat) :
    Integrable (process data initial n) (Tape.law (samplingLaw m hm)) := by
  have hi : Integrable id ((Tape.law (samplingLaw m hm)).map (process data initial n)) := by
    rw [process_law hm]
    exact Program.integrable_law _ _
  exact hi.comp_measurable (process_measurable data initial n)

theorem process_eq_average {m : Nat} (data : Fin m → ℝ) (initial : ℝ) (n : Nat)
    (hn : 0 < n) (tape : Nat → Fin m) :
    process data initial n tape = (∑ i ∈ Finset.range n, data (tape i)) / (n : ℝ) := by
  have h := weighted_fold data n (0, initial) (Tape.take n tape)
  simp only [zero_add, Nat.cast_zero, zero_mul, zero_add, Tape.take] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => data (tape i)) n] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr hn.ne')).mpr
    (by simpa [process, GradientOps.real, mul_comm] using h)

noncomputable def gradient {m : Nat} (data : Fin m → ℝ) (initial : ℝ)
    (n : Nat) (tape : Nat → Fin m) : ℝ := process data initial n tape - data (tape n)

def gradientUpdate {m : Nat} (data : Fin m → ℝ) (pair : ℝ × Fin m) : ℝ :=
  pair.1 - data pair.2

@[fun_prop] theorem measurable_gradientUpdate {m : Nat} (data : Fin m → ℝ) :
    Measurable (gradientUpdate data) := by
  unfold gradientUpdate
  stoch_measurability

/-- The conditional stochastic-gradient law depends on the current iterate.
It is derived from the proved independence of the actual iterate and fresh
sample, rather than supplied as a conditional-law assumption. -/
theorem gradient_conditional {m : Nat} (hm : 0 < m) (data : Fin m → ℝ)
    (initial : ℝ) (n : Nat) :
    HasCondDistrib (gradient data initial n) (process data initial n)
      (ConditionalKernel.update (Kernel.const ℝ (samplingLaw m hm).measure) (gradientUpdate data))
      (Tape.law (samplingLaw m hm)) := by
  have h := HasCondDistrib.of_independent (measurable_pi_apply n)
    (process_measurable data initial n) (state_fresh_independent hm data initial n).symm
  rw [Tape.coordinate_law] at h
  exact h.map (gradientUpdate data) (measurable_gradientUpdate data)

theorem gradient_condDistrib {m : Nat} (hm : 0 < m) (data : Fin m → ℝ)
    (initial : ℝ) (n : Nat) :
    condDistrib (gradient data initial n) (process data initial n) (Tape.law (samplingLaw m hm))
      =ᵐ[(Tape.law (samplingLaw m hm)).map (process data initial n)]
        ConditionalKernel.update (Kernel.const ℝ (samplingLaw m hm).measure) (gradientUpdate data) :=
  (gradient_conditional hm data initial n).ae_eq

/-- Although the iterate is adaptive, its fresh stochastic gradient is unbiased
conditionally on the complete past. -/
theorem gradient_unbiased {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) (initial : ℝ) (n : Nat) :
    (Tape.law (samplingLaw m hm))[gradient data initial n | Tape.history n] =ᵐ[
      Tape.law (samplingLaw m hm)] fun tape => process data initial n tape - populationMean data := by
  rw [show gradient data initial n = process data initial n - (fun tape => data (tape n)) from rfl]
  have h := condExp_sub (process_integrable hm data initial n)
    (IIDProcess.observation_integrable (samplingLaw m hm) data (by stoch_measurability)
      (by stoch_integrability) n) (Tape.history n)
  have hs := condExp_of_stronglyMeasurable (Tape.history.le n)
    (process_adapted data initial n) (process_integrable hm data initial n)
  have hd := Tape.fresh_condExp (samplingLaw m hm) n data (by stoch_measurability)
  have he : (∫ i, data i ∂(samplingLaw m hm).measure) = populationMean data :=
    by rw [samplingLaw_measure]; exact uniform_expectation hm data
  rw [hs] at h
  filter_upwards [h, hd] with tape hsub hdata
  simpa only [Pi.sub_apply, hdata, he] using hsub

theorem noise_martingale {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) :
    Martingale (IIDProcess.centeredSum (samplingLaw m hm) data) Tape.history
      (Tape.law (samplingLaw m hm)) :=
  IIDProcess.centeredSum_martingale _ data (by stoch_measurability) (by stoch_integrability)

/-- Almost-sure convergence of the actual quadratic SGD iterates. -/
theorem strong_convergence {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) (initial : ℝ) :
    ∀ᵐ tape ∂Tape.law (samplingLaw m hm),
      Tendsto (fun n => process data initial n tape) atTop (𝓝 (populationMean data)) := by
  have h := IIDProcess.strong_law (samplingLaw m hm) data
    (by stoch_measurability) (by stoch_integrability)
  have he : (∫ i, data i ∂(samplingLaw m hm).measure) = populationMean data :=
    by rw [samplingLaw_measure]; exact uniform_expectation hm data
  rw [he] at h
  filter_upwards [h] with tape htape
  apply htape.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (process_eq_average data initial n (by omega) tape).symm

noncomputable def stoppingTime {m : Nat} (data : Fin m → ℝ) (initial ε : ℝ) :
    (Nat → Fin m) → WithTop Nat :=
  hittingAfter (process data initial) (Metric.ball (populationMean data) ε) 1

theorem stoppingTime_isStoppingTime {m : Nat} (data : Fin m → ℝ) (initial ε : ℝ) :
    IsStoppingTime Tape.history (stoppingTime data initial ε) :=
  (process_adapted data initial).adapted.isStoppingTime_hittingAfter measurableSet_ball

/-- Entering any positive tolerance of the optimum happens almost surely. -/
theorem stoppingTime_finite {m : Nat} (hm : 0 < m) (data : Fin m → ℝ)
    (initial ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ tape ∂Tape.law (samplingLaw m hm), stoppingTime data initial ε tape ≠ ⊤ := by
  filter_upwards [strong_convergence hm data initial] with tape htape
  have hball := htape (Metric.ball_mem_nhds (populationMean data) hε)
  obtain ⟨n, hn, hclose⟩ := ((eventually_ge_atTop 1).and hball).exists
  intro htop
  exact (hittingAfter_eq_top_iff.mp htop n hn) hclose

/-- A finite executable horizon has an explicit probability of not yet stopping. -/
theorem stoppingTime_tail {m : Nat} (hm : 0 < m) (data : Fin m → ℝ)
    (initial ε : ℝ) (hε : 0 < ε) (N : Nat) (hN : 0 < N) :
    (Tape.law (samplingLaw m hm)) {tape | (N : WithTop Nat) < stoppingTime data initial ε tape} ≤
      ENNReal.ofReal (populationVariance data / ((N : ℝ)*ε^2)) := by
  have h := chebyshev N hN m hm data initial ε hε
  rw [← process_law hm data initial N,
    Measure.map_apply (process_measurable data initial N) (by stoch_measurability)] at h
  apply le_trans (measure_mono ?_) h
  intro tape hlate
  change ε ≤ |process data initial N tape - populationMean data|
  by_contra he
  have hclose : process data initial N tape ∈ Metric.ball (populationMean data) ε := by
    simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_not_ge he
  have hstop := hittingAfter_le_of_mem (u := process data initial)
    (s := Metric.ball (populationMean data) ε) (by omega : 1 ≤ N) hclose
  exact (not_lt_of_ge hstop) hlate

def certified (n m : Nat) (hm : 0 < m) (data : Fin m → Input.Number)
    (initial : Input.Number) : Program (Option Numeric.Certificate) :=
  (estimate GradientOps.audited n m hm data initial).map Numeric.certify

theorem certified_bound (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (ε : ℚ) (hε : 0 < ε) :
    (certified n m hm data initial).law.toOuterMeasure
        {c | Numeric.bad (populationMean (fun i => (data i).rational)) ε c} ≤
      ENNReal.ofReal (rationalDeviationBound (fun i => (data i).rational) n ε : ℝ) := by
  have h := rationalDeviationBound_correct n hn m hm (fun i => (data i).rational) ε hε
  have hr : (estimate GradientOps.audited n m hm data initial).map Input.Number.rational =
      sampleMean MeanOps.rational n hn m hm (fun i => (data i).rational) := by
    rw [estimate_map _ _ _ GradientOps.audited_rational_hom, rational_eq_mean n hn]
    rfl
  rw [← hr, Program.law_map, PMF.toOuterMeasure_map_apply] at h
  rw [certified, Program.law_map, PMF.toOuterMeasure_map_apply]
  apply le_trans (OuterMeasure.mono _ ?_) h
  intro number hnumber
  exact Numeric.bad_subset _ _ number hnumber

end Stochastic.SGD
