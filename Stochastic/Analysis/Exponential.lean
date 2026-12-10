-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Ville
public import Stochastic.Analysis.Concentration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

namespace Stochastic.Concentration

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def partialSum (Y : Nat → Ω → ℝ) (n : Nat) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n+1), Y i ω

def varianceSum (c : Nat → ℝ≥0) (n : Nat) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (c i : ℝ)

noncomputable def exponentialProcess (Y : Nat → Ω → ℝ) (c : Nat → ℝ≥0)
    (θ : ℝ) (n : Nat) (ω : Ω) : ℝ :=
  Real.exp (θ * partialSum Y n ω - θ^2 * varianceSum c n / 2)

omit [MeasurableSpace Ω] in
theorem exponentialProcess_succ (Y : Nat → Ω → ℝ) (c : Nat → ℝ≥0)
    (θ : ℝ) (n : Nat) (ω : Ω) :
    exponentialProcess Y c θ (n+1) ω =
      (exponentialProcess Y c θ n ω * Real.exp (-θ^2 * (c (n+1) : ℝ) / 2)) *
        Real.exp (θ * Y (n+1) ω) := by
  unfold exponentialProcess partialSum varianceSum
  rw [Finset.sum_range_succ (fun i => Y i ω) (n+1),
    Finset.sum_range_succ (fun i => (c i : ℝ)) (n+1)]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem partialSum_adapted {Y : Nat → Ω → ℝ}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›} (hY : StronglyAdapted ℱ Y) :
    StronglyAdapted ℱ (partialSum Y) := by
  intro n
  apply Measurable.stronglyMeasurable
  apply Finset.measurable_sum
  intro i hi
  exact ((hY i).mono (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).measurable

/-- The conditional MGF envelope yields the exponential supermartingale.
Integrability is explicit, so totalized integrals cannot justify the result. -/
theorem exponential_supermartingale {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›} (hY : StronglyAdapted ℱ Y) (θ : ℝ)
    (hsum : ∀ n, Integrable (fun ω => Real.exp (θ * partialSum Y n ω)) μ)
    (hfresh : ∀ n, Integrable (fun ω => Real.exp (θ * Y (n+1) ω)) μ)
    (hcond : ∀ n, ∀ᵐ ω ∂μ,
      (μ[fun ω => Real.exp (θ * Y (n+1) ω) | ℱ n]) ω ≤
        Real.exp ((c (n+1) : ℝ) * θ^2 / 2)) :
    Supermartingale (exponentialProcess Y c θ) ℱ μ := by
  have hadapt : StronglyAdapted ℱ (exponentialProcess Y c θ) := by
    intro n
    exact (((partialSum_adapted hY n).measurable.const_mul θ).sub_const _).exp.stronglyMeasurable
  have hint (n : Nat) : Integrable (exponentialProcess Y c θ n) μ := by
    change Integrable (fun ω => Real.exp (θ * partialSum Y n ω - θ^2 * varianceSum c n / 2)) μ
    simp_rw [Real.exp_sub, div_eq_mul_inv]
    exact (hsum n).mul_const (Real.exp (θ^2 * varianceSum c n / 2))⁻¹
  apply supermartingale_nat hadapt hint
  intro n
  let f : Ω → ℝ := fun ω =>
    exponentialProcess Y c θ n ω * Real.exp (-θ^2 * (c (n+1) : ℝ) / 2)
  let g : Ω → ℝ := fun ω => Real.exp (θ * Y (n+1) ω)
  have hfg : f * g = exponentialProcess Y c θ (n+1) := by
    funext ω
    exact (exponentialProcess_succ Y c θ n ω).symm
  have hpull := condExp_mul_of_stronglyMeasurable_left
    ((hadapt n).mul_const _) (hfg ▸ hint (n+1)) (hfresh n)
  rw [hfg] at hpull
  filter_upwards [hpull, hcond n] with ω hp hc
  rw [hp]
  change f ω * (μ[g | ℱ n]) ω ≤ exponentialProcess Y c θ n ω
  calc
    _ ≤ f ω * Real.exp ((c (n+1) : ℝ) * θ^2 / 2) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = exponentialProcess Y c θ n ω := by
      dsimp [f]
      rw [mul_assoc, ← Real.exp_add]
      have he : -θ^2 * (c (n+1) : ℝ) / 2 + (c (n+1) : ℝ) * θ^2 / 2 = 0 := by ring
      rw [he, Real.exp_zero, mul_one]

omit [IsProbabilityMeasure μ] in
theorem exponential_initial {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    (h0 : HasSubgaussianMGF (Y 0) (c 0) μ) (θ : ℝ) :
    (∫ ω, exponentialProcess Y c θ 0 ω ∂μ) ≤ 1 := by
  have hmgf := h0.mgf_le θ
  simp only [exponentialProcess, partialSum, varianceSum, Nat.zero_add, Finset.sum_range_one,
    Real.exp_sub, integral_div] at ⊢
  apply (div_le_one (Real.exp_pos _)).mpr
  simpa only [mgf, mul_comm (θ^2) (c 0 : ℝ)] using hmgf

/-- A line-crossing bound over all times, for either sign of `θ`. -/
theorem exponential_crossing {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0} (θ a : ℝ)
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›}
    (hZ : Supermartingale (exponentialProcess Y c θ) ℱ μ)
    (hinit : (∫ ω, exponentialProcess Y c θ 0 ω ∂μ) ≤ 1) :
    μ {ω | ∃ n, a ≤ θ * partialSum Y n ω - θ^2 * varianceSum c n / 2} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
  have hsub : {ω | ∃ n, a ≤ θ * partialSum Y n ω - θ^2 * varianceSum c n / 2} ⊆
      {ω | ∃ n, Real.exp a ≤ exponentialProcess Y c θ n ω} := by
    rintro ω ⟨n, hn⟩
    exact ⟨n, Real.exp_le_exp.mpr hn⟩
  apply (measure_mono hsub).trans
    ((ville hZ (fun _ _ => Real.exp_nonneg _) _ (Real.exp_pos a)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_neg]
  simpa only [one_div] using (div_le_div_iff_of_pos_right (Real.exp_pos a)).mpr hinit

theorem subgaussian_exponential [StandardBorelSpace Ω]
    {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›} (hY : StronglyAdapted ℱ Y)
    (h0 : HasSubgaussianMGF (Y 0) (c 0) μ)
    (hcond : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (Y (n+1)) (c (n+1)) μ)
    (θ : ℝ) : Supermartingale (exponentialProcess Y c θ) ℱ μ := by
  apply exponential_supermartingale hY θ
  · intro n
    exact (HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF hY h0 (n+1)
      (fun i _ => hcond i)).integrable_exp_mul θ
  · intro n
    exact (hcond n).integrable_exp_mul θ
  · intro n
    exact (hcond n).ae_condExp_le θ

end Stochastic.Concentration
