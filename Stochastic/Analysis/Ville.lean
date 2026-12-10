-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Stopping

@[expose] public section

namespace Stochastic.Concentration

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration Nat ‹MeasurableSpace Ω›} {Z : Nat → Ω → ℝ}

/-- Bounded optional sampling for a supermartingale has the opposite
expectation direction from a submartingale. -/
theorem supermartingale_stopped_expectation (hZ : Supermartingale Z ℱ μ)
    (τ : Ω → WithTop Nat) (hτ : IsStoppingTime ℱ τ) (N : Nat)
    (hN : ∀ ω, τ ω ≤ N) :
    (∫ ω, stoppedValue Z τ ω ∂μ) ≤ ∫ ω, Z 0 ω ∂μ := by
  have h := hZ.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : Nat))
    hτ (fun _ => bot_le) hN
  simp only [stoppedValue_const, stoppedValue_neg, Pi.neg_apply, integral_neg] at h
  linarith

def crossedBy (Z : Nat → Ω → ℝ) (a : ℝ) (N : Nat) : Set Ω :=
  ⋃ i : Fin (N+1), {ω | a ≤ Z i.val ω}

omit [MeasurableSpace Ω] in
theorem mem_crossedBy (a : ℝ) (N : Nat) (ω : Ω) :
    ω ∈ crossedBy Z a N ↔ ∃ n ≤ N, a ≤ Z n ω := by
  simp only [crossedBy, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hi⟩
  · rintro ⟨n, hn, hz⟩
    exact ⟨⟨n, Nat.lt_succ_iff.mpr hn⟩, hz⟩

omit [IsProbabilityMeasure μ] in
theorem crossedBy_measurable (hZ : Supermartingale Z ℱ μ) (a : ℝ) (N : Nat) :
    MeasurableSet (crossedBy Z a N) := by
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_le measurable_const ((hZ.stronglyMeasurable i.val).measurable.le (ℱ.le _))

/-- Ville's finite-horizon inequality counts every crossing of the threshold,
including a crossing at time zero. -/
theorem ville_finite (hZ : Supermartingale Z ℱ μ) (hnonneg : ∀ n ω, 0 ≤ Z n ω)
    (a : ℝ) (ha : 0 < a) (N : Nat) :
    μ (crossedBy Z a N) ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂μ)/a) := by
  let τ : Ω → WithTop Nat := fun ω => ((hittingBtwn Z (Set.Ici a) 0 N ω : Nat) : WithTop Nat)
  have hτ : IsStoppingTime ℱ τ :=
    hZ.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb : ∀ ω, τ ω ≤ N := by
    intro ω
    change (↑(hittingBtwn Z (Set.Ici a) 0 N ω) : WithTop Nat) ≤ (↑N : WithTop Nat)
    exact_mod_cast (hittingBtwn_le (u := Z) (s := Set.Ici a) (n := 0) (m := N) ω)
  have hstop : Integrable (stoppedValue Z τ) μ := by
    have h := hZ.neg.integrable_stoppedValue hτ hb
    simpa only [stoppedValue_neg, Pi.neg_apply, integrable_neg_iff] using h
  have hA := crossedBy_measurable hZ a N
  have hpoint : ∀ ω, (crossedBy Z a N).indicator (fun _ => a) ω ≤ stoppedValue Z τ ω := by
    intro ω
    by_cases hω : ω ∈ crossedBy Z a N
    · rw [Set.indicator_of_mem hω]
      obtain ⟨n, hn, hz⟩ := (mem_crossedBy a N ω).mp hω
      exact stoppedValue_hittingBtwn_mem (u := Z) (s := Set.Ici a)
        (n := 0) (m := N) (ω := ω) ⟨n, ⟨Nat.zero_le n, hn⟩, hz⟩
    · rw [Set.indicator_of_notMem hω]
      exact hnonneg _ ω
  have hle := integral_mono ((integrable_const a).indicator hA) hstop hpoint
  rw [integral_indicator hA, integral_const] at hle
  have hex := supermartingale_stopped_expectation hZ τ hτ N hb
  rw [ENNReal.le_ofReal_iff_toReal_le]
  · apply (le_div_iff₀ ha).mpr
    simpa only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ] using hle.trans hex
  · exact measure_ne_top _ _
  · exact div_nonneg (integral_nonneg (hnonneg 0)) ha.le

omit [MeasurableSpace Ω] in
theorem crossedBy_mono (a : ℝ) : Monotone (crossedBy Z a) := by
  intro N M hNM ω hω
  obtain ⟨n, hn, hz⟩ := (mem_crossedBy a N ω).mp hω
  exact (mem_crossedBy a M ω).mpr ⟨n, hn.trans hNM, hz⟩

/-- Ville's inequality on the entire discrete-time trajectory. -/
theorem ville (hZ : Supermartingale Z ℱ μ) (hnonneg : ∀ n ω, 0 ≤ Z n ω)
    (a : ℝ) (ha : 0 < a) :
    μ {ω | ∃ n, a ≤ Z n ω} ≤ ENNReal.ofReal ((∫ ω, Z 0 ω ∂μ)/a) := by
  have he : {ω | ∃ n, a ≤ Z n ω} = ⋃ N, crossedBy Z a N := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (mem_crossedBy a n ω).mpr ⟨n, le_rfl, hn⟩⟩
    · rintro ⟨N, hN⟩
      obtain ⟨n, _, hn⟩ := (mem_crossedBy a N ω).mp hN
      exact ⟨n, hn⟩
  rw [he, (crossedBy_mono a).measure_iUnion]
  exact iSup_le (fun N => ville_finite hZ hnonneg a ha N)

end Stochastic.Concentration
