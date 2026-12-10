-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Concentration
public import Stochastic.Analysis.Mean

@[expose] public section

namespace Stochastic

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

theorem centeredSum_average (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) (tape : Nat → Fin m) :
    (n : ℝ)⁻¹ * IIDProcess.centeredSum (Probability.ofProgram (Program.uniform m hm)) data n tape =
      average data (Tape.take n tape)-populationMean data := by
  unfold IIDProcess.centeredSum
  rw [show (Probability.ofProgram (Program.uniform m hm)).measure = (uniformLaw m hm).toMeasure by
    simp only [Probability.ofProgram, Probability.ofMeasure, Program.law_uniform],
    uniform_expectation hm data]
  have hsum := Fin.sum_univ_eq_sum_range (fun k => data (tape k)-populationMean data) n
  rw [← hsum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, average, Tape.take]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  ring

theorem mean_tape_law (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m) (data : Fin m → ℝ) :
    (sampleMean MeanOps.real n hn m hm data).law.toMeasure =
      (Tape.law (Probability.ofProgram (Program.uniform m hm))).map
        (fun tape => average data (Tape.take n tape)) := by
  rw [sampleMean_real_eq, Program.law_map,
    ← PMF.toMeasure_map (average data) _ (by stoch_measurability),
    ← Tape.program_prefix_law (Program.uniform m hm) n,
    Measure.map_map (by stoch_measurability) (Tape.measurable_prefix n)]
  rfl

theorem sampleMean_subgaussian (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) {c : ℝ≥0}
    (hbase : HasSubgaussianMGF (fun i => data i-populationMean data) c (uniformLaw m hm).toMeasure) :
    HasSubgaussianMGF (fun tape => average data (Tape.take n tape)-populationMean data)
      (c/n) (Tape.law (Probability.ofProgram (Program.uniform m hm))) := by
  have hb : HasSubgaussianMGF
      (fun i => data i-∫ j, data j ∂(Probability.ofProgram (Program.uniform m hm)).measure)
      c (Probability.ofProgram (Program.uniform m hm)).measure := by
    simpa only [Probability.ofProgram, Probability.ofMeasure, Program.law_uniform,
      uniform_expectation hm data] using hbase
  have h := (Concentration.iid_centered_subgaussian
    (Probability.ofProgram (Program.uniform m hm)) data Measurable.of_discrete hb n).const_mul
    ((n : ℝ)⁻¹)
  have hc : (NNReal.mk (((n : ℝ)⁻¹)^2) (sq_nonneg _))*((n : ℝ≥0)*c) = c/(n : ℝ≥0) := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_div]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  unfold NNReal.mk at hc
  rw [hc] at h
  simpa only [centeredSum_average n hn m hm data] using h

/-- An exponential concentration bound for the output law of the executable
mean. The centered observation's sub-Gaussian proxy is divided by `n`. -/
theorem sampleMean_exponential (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) {c : ℝ≥0}
    (hbase : HasSubgaussianMGF (fun i => data i-populationMean data) c (uniformLaw m hm).toMeasure)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (sampleMean MeanOps.real n hn m hm data).law.toMeasure
      {x | ε ≤ |x-populationMean data|} ≤
        ENNReal.ofReal (2*Real.exp (-ε^2/(2*(c/(n : ℝ))))) := by
  rw [mean_tape_law, Measure.map_apply (by stoch_measurability) (by stoch_measurability)]
  exact Concentration.subgaussian_absolute (sampleMean_subgaussian n hn m hm data hbase) hε

/-- Bounded finite data automatically supply the required sub-Gaussian
condition, without assuming a Gaussian observation distribution. -/
theorem sampleMean_hoeffding (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) (a b : ℝ) (hbound : ∀ i, data i ∈ Set.Icc a b)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (sampleMean MeanOps.real n hn m hm data).law.toMeasure {x | ε ≤ |x-populationMean data|} ≤
      ENNReal.ofReal (2*Real.exp (-ε^2/(2*((‖b-a‖₊/2)^2/(n : ℝ))))) := by
  have hb := hasSubgaussianMGF_of_mem_Icc (μ := (uniformLaw m hm).toMeasure)
    (Measurable.of_discrete (f := data)).aemeasurable (Filter.Eventually.of_forall hbound)
  rw [uniform_expectation hm data] at hb
  exact sampleMean_exponential n hn m hm data hb ε hε

namespace Concentration

noncomputable def meanBoundary (c : ℝ≥0) (δ : ℝ) (n : Nat) : ℝ := boundary ((n+1)*c) δ n/(n+1)

theorem mean_boundary_tail (m : Nat) (hm : 0 < m) (data : Fin m → ℝ) {c : ℝ≥0}
    (hc : 0 < c)
    (hbase : HasSubgaussianMGF (fun i => data i-populationMean data) c (uniformLaw m hm).toMeasure)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : Nat) :
    (Tape.law (Probability.ofProgram (Program.uniform m hm)))
      {tape | meanBoundary c δ n ≤ |average data (Tape.take (n+1) tape)-populationMean data|} ≤
        ENNReal.ofReal (budget δ n) := by
  have hb : HasSubgaussianMGF
      (fun i => data i-∫ j, data j ∂(Probability.ofProgram (Program.uniform m hm)).measure)
      c (Probability.ofProgram (Program.uniform m hm)).measure := by
    simpa only [Probability.ofProgram, Probability.ofMeasure, Program.law_uniform,
      uniform_expectation hm data] using hbase
  have h := subgaussian_absolute (iid_centered_subgaussian
    (Probability.ofProgram (Program.uniform m hm)) data Measurable.of_discrete hb (n+1))
    (boundary_nonneg ((n+1)*c) δ n)
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [boundary_calibration _ (mul_pos (by positivity) hc) δ hδ hδ1 n] at h
  have hevent :
      {tape | meanBoundary c δ n ≤ |average data (Tape.take (n+1) tape)-populationMean data|} =
      {tape | boundary ((n+1)*c) δ n ≤
        |IIDProcess.centeredSum (Probability.ofProgram (Program.uniform m hm)) data (n+1) tape|} := by
    ext tape
    simp only [Set.mem_ofPred_eq]
    rw [← centeredSum_average (n+1) (by omega) m hm data tape]
    simp only [meanBoundary, abs_mul, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
    rw [abs_of_pos (by positivity : 0 < ((n : ℝ)+1)⁻¹),
      mul_comm (boundary _ _ _) _,
      mul_le_mul_iff_of_pos_left (by positivity : 0 < ((n : ℝ)+1)⁻¹)]
  rw [hevent]
  exact h

/-- Simultaneous intervals for every positive sample count. Their validity
is retained when a count is selected after looking at the observations. -/
theorem mean_confidence_sequence (m : Nat) (hm : 0 < m) (data : Fin m → ℝ) {c : ℝ≥0}
    (hc : 0 < c)
    (hbase : HasSubgaussianMGF (fun i => data i-populationMean data) c (uniformLaw m hm).toMeasure)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Tape.law (Probability.ofProgram (Program.uniform m hm)))
      (⋃ n, {tape | meanBoundary c δ n ≤ |average data (Tape.take (n+1) tape)-populationMean data|}) ≤
        ENNReal.ofReal δ :=
  confidence_sequence _ hδ.le (mean_boundary_tail m hm data hc hbase δ hδ hδ1)

end Concentration
end Stochastic
