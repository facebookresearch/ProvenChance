-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.BinaryMean
public import Stochastic.Randomness.PolynomialBlocks
@[expose] public section
namespace Stochastic.BinaryMean
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable def seedLaw : Measure (EntropyVector.Words 1) := (EntropyVector.seedProgram 1).law.toMeasure
instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

theorem word_memLp (f : EntropyVector.Words 1 → ℝ) (p : Nat) : MemLp f p seedLaw := by
  let : Finite (EntropyVector.Words 1) := PolynomialBlocks.finite_words 1
  have hm : AEStronglyMeasurable f seedLaw := (measurable_of_finite f).aestronglyMeasurable
  exact eLpNorm_lt_top_of_finite hm

theorem bucket_measure (b : Nat) (hb : b ≤ 32) (point : Fin BinaryGenerator.cardinal) :
    seedLaw.map (CountMin.bucket b point)=(uniformLaw (2^b) (Nat.two_pow_pos b)).toMeasure := by
  rw [seedLaw,PMF.toMeasure_map _ _ (CountMin.measurable_bucket b point),CountMin.bucket_law b hb]
  simp only [Program.law_uniform]

theorem observation_expectation (b : Nat) (hb : b ≤ 32) (data : Fin (2^b) → ℝ)
    (point : Fin BinaryGenerator.cardinal) :
    (∫ source, data (CountMin.bucket b point source) ∂seedLaw)=populationMean data := by
  rw [← integral_map (f := data) (CountMin.measurable_bucket b point).aemeasurable
    (Measurable.of_discrete (f := data)).aestronglyMeasurable,bucket_measure b hb]
  exact uniform_expectation (Nat.two_pow_pos b) data

theorem observation_variance (b : Nat) (hb : b ≤ 32) (data : Fin (2^b) → ℝ)
    (point : Fin BinaryGenerator.cardinal) :
    variance (fun source => data (CountMin.bucket b point source)) seedLaw=populationVariance data := by
  have h := variance_map (μ := seedLaw) (X := data) (Y := CountMin.bucket b point)
    (Measurable.of_discrete (f := data)).aemeasurable (CountMin.measurable_bucket b point).aemeasurable
  rw [bucket_measure b hb,uniform_variance (Nat.two_pow_pos b) data] at h
  simpa only [Function.comp_def] using h.symm

theorem expectation (b : Nat) (hb : b ≤ 32) (n : Nat) (hn : 0 < n)
    (hnq : n ≤ BinaryGenerator.cardinal) (data : Fin (2^b) → ℝ) :
    (∫ source, evaluate b MeanOps.real n hnq data source ∂seedLaw)=populationMean data := by
  simp_rw [evaluate_real,average,div_eq_mul_inv]
  rw [integral_mul_const,integral_finsetSum]
  · simp only [counters,observation_expectation b hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  · intro i _
    exact (word_memLp _ 1).integrable (by norm_num)

theorem variance (b : Nat) (hb : b ≤ 32) (n : Nat) (hn : 0 < n)
    (hnq : n ≤ BinaryGenerator.cardinal) (data : Fin (2^b) → ℝ) :
    ProbabilityTheory.variance (evaluate b MeanOps.real n hnq data) seedLaw=populationVariance data/(n : ℝ) := by
  have hs : ProbabilityTheory.variance (fun source => ∑ i : Fin n,
      data (CountMin.bucket b (Fin.castLE hnq i) source)) seedLaw=(n : ℝ)*populationVariance data := by
    have h := IndepFun.variance_sum (s := Finset.univ)
      (X := fun i : Fin n => fun source => data (CountMin.bucket b (Fin.castLE hnq i) source))
      (μ := seedLaw) (fun _ _ => word_memLp _ 2)
      (fun i _ j _ hij => (CountMin.buckets_independent b _ _
        (fun h => hij (Fin.castLE_injective hnq h))).comp
          (Measurable.of_discrete (f := data)) (Measurable.of_discrete (f := data)))
    have hfun : (∑ i : Fin n, fun source => data (CountMin.bucket b (Fin.castLE hnq i) source))=
        fun source => ∑ i : Fin n, data (CountMin.bucket b (Fin.castLE hnq i) source) := by
      funext source
      simp only [Finset.sum_apply]
    rw [hfun] at h
    simpa only [observation_variance b hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  have he : evaluate b MeanOps.real n hnq data=
      fun source => (n : ℝ)⁻¹*∑ i : Fin n, data (CountMin.bucket b (Fin.castLE hnq i) source) := by
    funext source
    rw [evaluate_real]
    simp only [average,counters,div_eq_mul_inv,mul_comm]
  rw [he,variance_const_mul,hs]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

theorem chebyshev (b : Nat) (hb : b ≤ 32) (n : Nat) (hn : 0 < n)
    (hnq : n ≤ BinaryGenerator.cardinal) (data : Fin (2^b) → ℝ) (epsilon : ℝ) (he : 0 < epsilon) :
    seedLaw {source | epsilon ≤ |evaluate b MeanOps.real n hnq data source-populationMean data|} ≤
      ENNReal.ofReal (populationVariance data/((n : ℝ)*epsilon^2)) := by
  have h := meas_ge_le_variance_div_sq (μ := seedLaw) (X := evaluate b MeanOps.real n hnq data)
    (word_memLp _ 2) he
  simpa only [expectation b hb n hn hnq data,variance b hb n hn hnq data,div_div,mul_comm] using h

theorem rational_chebyshev (b : Nat) (hb : b ≤ 32) (n : Nat) (hn : 0 < n)
    (hnq : n ≤ BinaryGenerator.cardinal) (data : Fin (2^b) → ℚ) (epsilon : ℝ) (he : 0 < epsilon) :
    seedLaw {source | epsilon ≤ |((evaluate b MeanOps.rational n hnq data source : ℚ) : ℝ)-
      populationMean (fun i => (data i : ℝ))|} ≤
      ENNReal.ofReal (populationVariance (fun i => (data i : ℝ))/((n : ℝ)*epsilon^2)) := by
  have h := chebyshev b hb n hn hnq (fun i => (data i : ℝ)) epsilon he
  simpa only [evaluate_hom b MeanOps.rational MeanOps.real (fun value : ℚ => (value : ℝ))
    MeanOps.rational_real_hom,Function.comp_def] using h

end Stochastic.BinaryMean
