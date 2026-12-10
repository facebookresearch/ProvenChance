-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Admissible
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

namespace Stochastic.Optimization

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal

/-- A bounded total expected nonnegative cost gives summable sample-path
cost almost surely. Measurability and integrability are explicit. -/
theorem ae_summable_of_expected_sum_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Nat → Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n ω, 0 ≤ f n ω) (C : ℝ)
    (hb : ∀ N, (∑ n ∈ Finset.range N, ∫ ω, f n ω ∂μ) ≤ C) :
    ∀ᵐ ω ∂μ, Summable (fun n => f n ω) := by
  have htotal : (∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂μ) ≤ ENNReal.ofReal C := by
    rw [lintegral_tsum (fun n => (hf n).ennreal_ofReal.aemeasurable)]
    apply ENNReal.tsum_le_of_sum_range_le
    intro N
    have he (n : Nat) : (∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) =
        ENNReal.ofReal (∫ ω, f n ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Filter.Eventually.of_forall (hn n))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => integral_nonneg (hn n))]
    exact ENNReal.ofReal_le_ofReal (hb N)
  have hmeas : AEMeasurable (fun ω => ∑' n, ENNReal.ofReal (f n ω)) μ :=
    AEMeasurable.tsum (fun n => (hf n).ennreal_ofReal.aemeasurable)
  have hfinite := ae_lt_top' hmeas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htotal)
  filter_upwards [hfinite] with ω hω
  exact (ENNReal.summable_toReal hω.ne).congr (fun n => ENNReal.toReal_ofReal (hn n ω))

/-- Nonnegative nonsummable weights and summable weighted costs force
arbitrarily late costs below every positive tolerance. -/
theorem arbitrarily_late_small_of_weighted_summable (weight cost : Nat → ℝ)
    (hw : ∀ n, 0 ≤ weight n) (_hc : ∀ n, 0 ≤ cost n)
    (hdiv : ¬ Summable weight) (hs : Summable (fun n => weight n*cost n)) :
    ∀ ε : ℝ, 0 < ε → ∀ N : Nat, ∃ n ≥ N, cost n < ε := by
  intro ε hε N
  by_contra! hnone
  have htail : Summable (fun n => (weight (n+N)*cost (n+N))/ε) :=
    ((summable_nat_add_iff N).mpr hs).div_const ε
  have hweights : Summable (fun n => weight (n+N)) :=
    htail.of_nonneg_of_le (fun n => hw (n+N)) (fun n => by
      apply (le_div_iff₀ hε).mpr
      have h := mul_le_mul_of_nonneg_left (hnone (n+N) (by omega)) (hw (n+N))
      simpa only [mul_comm] using h)
  exact hdiv ((summable_nat_add_iff N).mp hweights)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

namespace SmoothKernel

noncomputable def pathStationarity (model : SmoothKernel E) (rate : LearningRate E)
    (n : Nat) (path : Nat → E) : ℝ :=
  rate.value n (Trajectory.take n path)*‖model.gradient (path n)‖^2

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem pathStationarity_measurable (model : SmoothKernel E) (rate : LearningRate E) (n : Nat) :
    Measurable (model.pathStationarity rate n) :=
  ((rate.measurable n).comp (Trajectory.measurable_prefix n)).mul
    ((model.gradient_measurable.comp (measurable_pi_apply n)).norm.pow_const 2)

theorem pathStationarity_integrable (model : SmoothKernel E) (rate : LearningRate E)
    (hb : rate.Bounded) (initial : Probability E) (n : Nat) :
    Integrable (model.pathStationarity rate n) (model.trajectory rate initial).law := by
  have h := (model.weightedStationarity_integrable rate hb initial n).comp_measurable
    (Trajectory.measurable_prefix n)
  exact h

omit [CompleteSpace E] in
theorem pathStationarity_expectation (model : SmoothKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) :
    (∫ path, model.pathStationarity rate n path ∂(model.trajectory rate initial).law) =
      model.weightedStationarity rate initial n := by
  unfold weightedStationarity GradientKernel.historyLaw
  rw [integral_map (φ := Trajectory.take n)
    (f := fun h => rate.value n h*‖model.gradient (current n h)‖^2)
    (Trajectory.measurable_prefix n).aemeasurable
    ((rate.measurable n).mul ((model.gradient_measurable.comp
      (measurable_pi_apply _)).norm.pow_const 2)).stronglyMeasurable.aestronglyMeasurable]
  rfl

/-- A finite expected squared-step budget gives almost-sure summability of
weighted squared gradients for the actual continuous-oracle trajectory. -/
theorem ae_weighted_stationarity_summable (model : SmoothKernel E) (rate : LearningRate E)
    (hr : rate.Bounded) (initial : Probability E) (u : E)
    (hi : Integrable (fun x => ‖x-u‖^2) initial.measure)
    (B : ℝ) (hb : ∀ N, (∑ n ∈ Finset.range N, model.energy rate initial n) ≤ B) :
    ∀ᵐ path ∂(model.trajectory rate initial).law,
      Summable (fun n => rate.value n (Trajectory.take n path)*‖model.gradient (path n)‖^2) := by
  apply ae_summable_of_expected_sum_bound (model.pathStationarity rate)
    (model.pathStationarity_measurable rate) (model.pathStationarity_integrable rate hr initial)
    (fun n path => mul_nonneg (rate.nonneg n _) (sq_nonneg _))
    ((∫ x, model.objective x ∂initial.measure)-model.lower + model.lipschitz/2*model.moment*B)
  intro N
  simp_rw [model.pathStationarity_expectation]
  have h := model.weighted_stationarity_bounded rate hr initial u hi N
  have hL := model.lipschitz_nonneg
  have hM := model.moment_nonneg
  have he := mul_le_mul_of_nonneg_left (hb N)
    (by positivity : 0 ≤ model.lipschitz/2*model.moment)
  linarith

/-- Almost-sure stationarity in the liminf sense. A last-iterate or global
minimum claim would require stronger assumptions than this oracle contract. -/
theorem ae_arbitrarily_late_stationary (model : SmoothKernel E) (rate : LearningRate E)
    (hr : rate.Bounded) (initial : Probability E) (u : E)
    (hi : Integrable (fun x => ‖x-u‖^2) initial.measure)
    (B : ℝ) (hb : ∀ N, (∑ n ∈ Finset.range N, model.energy rate initial n) ≤ B)
    (hdiv : ∀ᵐ path ∂(model.trajectory rate initial).law,
      ¬ Summable (fun n => rate.value n (Trajectory.take n path))) :
    ∀ᵐ path ∂(model.trajectory rate initial).law,
      ∀ ε : ℝ, 0 < ε → ∀ N : Nat, ∃ n ≥ N, ‖model.gradient (path n)‖^2 < ε := by
  filter_upwards [model.ae_weighted_stationarity_summable rate hr initial u hi B hb, hdiv]
    with path hs hd
  exact arbitrarily_late_small_of_weighted_summable _ _ (fun n => rate.nonneg n _)
    (fun n => sq_nonneg _) hd hs

end SmoothKernel
end Stochastic.Optimization
