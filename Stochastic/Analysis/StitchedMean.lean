-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Stitching
public import Stochastic.Analysis.MeanConcentration

@[expose] public section

namespace Stochastic.Concentration

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

variable {α : Type*} [MeasurableSpace α]

/-- The first `n+1` observations are visible at time `n`. This aligns the
positive-count partial sums with the supermartingale's time-zero convention. -/
def observedHistory : Filtration Nat (inferInstance : MeasurableSpace (Nat → α)) where
  seq n := Tape.history (n+1)
  mono' _ _ h := Tape.history.mono (Nat.add_le_add_right h 1)
  le' n := Tape.history.le (n+1)

noncomputable def iidIncrement (p : Probability α) (f : α → ℝ)
    (i : Nat) (tape : Nat → α) : ℝ := f (tape i) - ∫ x, f x ∂p.measure

theorem iidIncrement_adapted (p : Probability α) (f : α → ℝ) (hf : Measurable f) :
    StronglyAdapted observedHistory (iidIncrement p f) := by
  intro n
  have hr : Measurable[Tape.history (n+1)]
      ((Finset.range (n+1)).restrict : (Nat → α) → _) := comap_measurable _
  exact ((hf.comp (measurable_pi_apply (⟨n, by simp⟩ : Finset.range (n+1)))).comp
    hr).sub_const _ |>.stronglyMeasurable

theorem iidIncrement_subgaussian (p : Probability α) (f : α → ℝ) (_hf : Measurable f)
    {c : ℝ≥0} (hbase : HasSubgaussianMGF
      (fun x => f x - ∫ y, f y ∂p.measure) c p.measure) (i : Nat) :
    HasSubgaussianMGF (iidIncrement p f i) c (Tape.law p) := by
  have hmap : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂p.measure) c
      ((Tape.law p).map (fun tape : Nat → α => tape i)) := by
    rwa [Tape.coordinate_law]
  exact HasSubgaussianMGF.of_map (μ := Tape.law p)
    (Y := fun tape : Nat → α => tape i)
    (X := fun x => f x - ∫ y, f y ∂p.measure)
    (measurable_pi_apply i).aemeasurable hmap

theorem iid_exponential (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    {c : ℝ≥0} (hbase : HasSubgaussianMGF
      (fun x => f x - ∫ y, f y ∂p.measure) c p.measure) (θ : ℝ) :
    Supermartingale (exponentialProcess (iidIncrement p f) (fun _ => c) θ)
      observedHistory (Tape.law p) := by
  apply exponential_supermartingale (iidIncrement_adapted p f hf) θ
  · intro n
    exact (iid_centered_subgaussian p f hf hbase (n+1)).integrable_exp_mul θ
  · intro n
    exact (iidIncrement_subgaussian p f hf hbase (n+1)).integrable_exp_mul θ
  · intro n
    have hfresh := Tape.fresh_condExp p (n+1)
      (fun x => Real.exp (θ * (f x - ∫ y, f y ∂p.measure)))
      ((hf.sub_const _).const_mul θ).exp
    filter_upwards [hfresh] with tape ht
    change (Tape.law p)[fun tape => Real.exp (θ * (f (tape (n+1)) -
      ∫ y, f y ∂p.measure)) | Tape.history (n+1)] tape ≤ _
    rw [ht]
    exact hbase.mgf_le θ

theorem iid_stitched_sum (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    {c : ℝ≥0} (hc : 0 < c) (hbase : HasSubgaussianMGF
      (fun x => f x - ∫ y, f y ∂p.measure) c p.measure)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Tape.law p) (⋃ n, {tape | epochBoundary c δ (countEpoch n) ≤
      |partialSum (iidIncrement p f) n tape|}) ≤ ENNReal.ofReal δ :=
  stitched_confidence (iid_exponential p f hf hbase)
    (exponential_initial (iidIncrement_subgaussian p f hf hbase 0))
    (NNReal.coe_pos.mpr hc) hδ hδ1 countEpoch (countEpoch_clock c)

noncomputable def stitchedMeanBoundary (c : ℝ≥0) (δ : ℝ) (n : Nat) : ℝ :=
  epochBoundary c δ (countEpoch n) / (n+1 : Nat)

/-- An explicit finite-count bound exhibits the `log(log2(n+1)+2)` penalty.
This is stronger than describing the boundary's asymptotic order in prose. -/
theorem stitchedMeanBoundary_sq_upper {c : ℝ≥0} (hc : 0 < c)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : Nat) :
    (stitchedMeanBoundary c δ n)^2 ≤
      4*c*(Real.log (2/δ) + 2*Real.log ((countEpoch n : ℝ)+2)) / (n+1 : Nat) := by
  have hm : (0 : ℝ) < (n+1 : Nat) := by positivity
  have hl := (countEpoch_clock c n).1
  simp only [varianceSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hl
  have ha := (epochLog_pos hδ hδ1 (countEpoch n)).le
  unfold stitchedMeanBoundary
  rw [div_pow, epochBoundary_sq (NNReal.coe_pos.mpr hc) hδ hδ1]
  calc
    _ ≤ (4*((n+1 : Nat)*c)*epochLog δ (countEpoch n)) / (n+1 : Nat)^2 := by
      apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hm)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hl ha]
    _ = (4*c*epochLog δ (countEpoch n)) / (n+1 : Nat) := by field_simp
    _ ≤ _ := (div_le_div_iff_of_pos_right hm).mpr
      (mul_le_mul_of_nonneg_left (epochLog_upper hδ (countEpoch n)) (by positivity))

theorem iid_stitched_mean (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    {c : ℝ≥0} (hc : 0 < c) (hbase : HasSubgaussianMGF
      (fun x => f x - ∫ y, f y ∂p.measure) c p.measure)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Tape.law p) (⋃ n, {tape | stitchedMeanBoundary c δ n ≤
      |partialSum (iidIncrement p f) n tape / (n+1 : Nat)|}) ≤ ENNReal.ofReal δ := by
  have he (n : Nat) : {tape : Nat → α | stitchedMeanBoundary c δ n ≤
      |partialSum (iidIncrement p f) n tape / (n+1 : Nat)|} =
      {tape | epochBoundary c δ (countEpoch n) ≤ |partialSum (iidIncrement p f) n tape|} := by
    ext tape
    simp only [Set.mem_ofPred_eq, stitchedMeanBoundary, abs_div]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (n+1 : Nat)),
      div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (n+1 : Nat))]
  simp_rw [he]
  exact iid_stitched_sum p f hf hc hbase δ hδ hδ1

/-- The selected count may inspect the entire tape. No stopping-time or
independence condition on the selector is needed for a simultaneous bound. -/
theorem iid_stitched_selected (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    {c : ℝ≥0} (hc : 0 < c) (hbase : HasSubgaussianMGF
      (fun x => f x - ∫ y, f y ∂p.measure) c p.measure)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (time : (Nat → α) → Nat) :
    (Tape.law p) {tape | stitchedMeanBoundary c δ (time tape) ≤
      |partialSum (iidIncrement p f) (time tape) tape / (time tape+1 : Nat)|} ≤
      ENNReal.ofReal δ := by
  apply (measure_mono ?_).trans (iid_stitched_mean p f hf hc hbase δ hδ hδ1)
  intro tape ht
  exact Set.mem_iUnion.mpr ⟨time tape, ht⟩

/-- At zero variance, every centered partial sum is exactly zero almost
surely. A closed zero-width interval is valid; using `0 ≤ |error|` as its bad
event would incorrectly include every outcome. -/
theorem iid_zero_variance (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    (hbase : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂p.measure) 0 p.measure) :
    ∀ᵐ tape ∂Tape.law p, ∀ n, partialSum (iidIncrement p f) n tape = 0 := by
  rw [ae_all_iff]
  intro n
  have h : HasSubgaussianMGF (partialSum (iidIncrement p f) n) 0 (Tape.law p) := by
    have he : partialSum (iidIncrement p f) n = IIDProcess.centeredSum p f (n+1) := by
      funext tape
      rfl
    rw [he]
    simpa only [mul_zero] using iid_centered_subgaussian p f hf hbase (n+1)
  exact h.ae_eq_zero_of_hasSubgaussianMGF_zero

/-- The finite dataset mean uses the same positive-count IID prefix, so its
simultaneous statistical guarantee applies to the executable mean law. -/
theorem sampleMean_stitched (m : Nat) (hm : 0 < m) (data : Fin m → ℝ) {c : ℝ≥0}
    (hc : 0 < c)
    (hbase : HasSubgaussianMGF (fun i => data i-populationMean data) c (uniformLaw m hm).toMeasure)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Tape.law (Probability.ofProgram (Program.uniform m hm)))
      (⋃ n, {tape | stitchedMeanBoundary c δ n ≤
        |average data (Tape.take (n+1) tape)-populationMean data|}) ≤ ENNReal.ofReal δ := by
  have hb : HasSubgaussianMGF
      (fun i => data i-∫ j, data j ∂(Probability.ofProgram (Program.uniform m hm)).measure)
      c (Probability.ofProgram (Program.uniform m hm)).measure := by
    simpa only [Probability.ofProgram, Probability.ofMeasure, Program.law_uniform,
      uniform_expectation hm data] using hbase
  have he (n : Nat) (tape : Nat → Fin m) :
      partialSum (iidIncrement (Probability.ofProgram (Program.uniform m hm)) data) n tape /
        (n+1 : Nat) = average data (Tape.take (n+1) tape)-populationMean data := by
    rw [div_eq_mul_inv, mul_comm]
    exact centeredSum_average (n+1) (by omega) m hm data tape
  have h := iid_stitched_mean (Probability.ofProgram (Program.uniform m hm)) data
    Measurable.of_discrete hc hb δ hδ hδ1
  simpa only [he] using h

end Stochastic.Concentration
