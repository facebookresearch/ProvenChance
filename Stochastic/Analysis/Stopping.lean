-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Process
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace Stochastic.OptionalStopping

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration Nat ‹MeasurableSpace Ω›}
  {M : Nat → Ω → ℝ}

def truncate (τ : Ω → WithTop Nat) (n : Nat) : Ω → WithTop Nat :=
  fun ω => min (τ ω) n

theorem truncate_stopping (τ : Ω → WithTop Nat) (hτ : IsStoppingTime ℱ τ) (n : Nat) :
    IsStoppingTime ℱ (truncate τ n) := hτ.min (isStoppingTime_const ℱ n)

theorem bounded_expectation (hM : Martingale M ℱ μ) (τ : Ω → WithTop Nat)
    (hτ : IsStoppingTime ℱ τ) (n : Nat) (hn : ∀ ω, τ ω ≤ n) :
    (∫ ω, stoppedValue M τ ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
  have h0 := isStoppingTime_const ℱ (0 : Nat)
  have hle : (fun _ : Ω => (0 : WithTop Nat)) ≤ τ := fun _ => bot_le
  have hp := hM.submartingale.expected_stoppedValue_mono h0 hτ hle hn
  have hm := hM.neg.submartingale.expected_stoppedValue_mono h0 hτ hle hn
  simp only [stoppedValue_const] at hp
  simp only [stoppedValue_const, stoppedValue_neg, Pi.neg_apply, integral_neg] at hm
  linarith

omit [IsProbabilityMeasure μ] in
/-- Truncation eventually leaves every finite stopping time unchanged. No
assumption about the process's convergence is needed for this step. -/
theorem truncate_converges (τ : Ω → WithTop Nat)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => stoppedValue M (truncate τ n) ω) atTop
      (𝓝 (stoppedValue M τ ω)) := by
  filter_upwards [hfinite] with ω hω
  lift τ ω to Nat using hω with k hk
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  change M (τ ω).untopA ω = M (min (τ ω) (n : WithTop Nat)).untopA ω
  have hle : τ ω ≤ (n : WithTop Nat) := by
    rw [← hk]
    exact WithTop.coe_le_coe.mpr hn
  exact congrArg (fun t : WithTop Nat => M t.untopA ω) (min_eq_left hle).symm

/-- Unbounded optional stopping with the essential uniform-integrability
hypothesis on the truncated stopped values. Almost-sure finiteness by itself
does not imply this theorem. -/
theorem expectation_of_uniformIntegrable (hM : Martingale M ℱ μ)
    (τ : Ω → WithTop Nat) (hτ : IsStoppingTime ℱ τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hUI : UniformIntegrable (fun n => stoppedValue M (truncate τ n)) 1 μ) :
    Integrable (stoppedValue M τ) μ ∧
      (∫ ω, stoppedValue M τ ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
  have hc := truncate_converges (M := M) τ hfinite
  have hi (n : Nat) : Integrable (stoppedValue M (truncate τ n)) μ :=
    hM.submartingale.integrable_stoppedValue (truncate_stopping τ hτ n)
      (fun _ => min_le_right _ _)
  have hg := hUI.integrable_of_ae_tendsto hc
  have hL := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl (by simp)
    (fun n => (hi n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hg)
    hUI.unifIntegrable hc
  have ht := tendsto_integral_of_L1' (stoppedValue M τ) (Eventually.of_forall hi) hL
  have he (n : Nat) : (∫ ω, stoppedValue M (truncate τ n) ω ∂μ) = ∫ ω, M 0 ω ∂μ :=
    bounded_expectation hM _ (truncate_stopping τ hτ n) n (fun _ => min_le_right _ _)
  exact ⟨hg, tendsto_nhds_unique ht (by simpa only [he] using
    (tendsto_const_nhds : Tendsto (fun _ : Nat => ∫ ω, M 0 ω ∂μ) atTop _))⟩

/-- An integrable common bound is a directly usable sufficient condition. -/
theorem expectation_of_domination (hM : Martingale M ℱ μ)
    (τ : Ω → WithTop Nat) (hτ : IsStoppingTime ℱ τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) (bound : Ω → ℝ) (hb : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, ‖stoppedValue M (truncate τ n) ω‖ ≤ bound ω) :
    (∫ ω, stoppedValue M τ ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
  have ht := tendsto_integral_of_dominated_convergence bound
    (fun n => (hM.submartingale.integrable_stoppedValue (truncate_stopping τ hτ n)
      (fun _ => min_le_right _ _)).aestronglyMeasurable) hb hbound
    (truncate_converges (M := M) τ hfinite)
  have he (n : Nat) : (∫ ω, stoppedValue M (truncate τ n) ω ∂μ) = ∫ ω, M 0 ω ∂μ :=
    bounded_expectation hM _ (truncate_stopping τ hτ n) n (fun _ => min_le_right _ _)
  exact tendsto_nhds_unique ht (by simpa only [he] using
    (tendsto_const_nhds : Tendsto (fun _ : Nat => ∫ ω, M 0 ω ∂μ) atTop _))

end Stochastic.OptionalStopping
