-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Mean
public import Stochastic.IID
public import Stochastic.Measurability
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Statistical guarantees for the executable empirical mean algorithm

Theorems refer to the law of `sampleMean`. The real and rational interpretations
are related as programs, and the streaming implementation is connected to the
IID product measure used in the moment calculations.
-/

namespace Stochastic

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MeanOps

/-- The real-number interpretation used for mathematical analysis. -/
noncomputable def real : MeanOps ℝ where
  zero := 0
  add := (· + ·)
  divideByNat x n := x / (n : ℝ)

/-- Exact rational arithmetic agrees with its embedding into the reals. -/
theorem rational_real_hom : Hom rational real (fun x : ℚ => (x : ℝ)) where
  map_zero := by simp [rational, real]
  map_add a b := by simp [rational, real]
  map_divide a n := by simp [rational, real]

end MeanOps

/-- The executable rational estimator is exactly the real estimator after
embedding its input and output into the reals. -/
theorem sampleMean_rational_real (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) :
    (sampleMean MeanOps.rational n hn m hm data).map (fun x : ℚ => (x : ℝ)) =
      sampleMean MeanOps.real n hn m hm (fun i => (data i : ℝ)) :=
  sampleMean_map _ _ _ MeanOps.rational_real_hom n hn m hm data

/-- The mean of the finite population, with denominator `m`. -/
noncomputable def populationMean {m : Nat} (data : Fin m → ℝ) : ℝ :=
  (∑ i, data i) / (m : ℝ)

/-- Population variance, with denominator `m`, not the sample-variance correction. -/
noncomputable def populationVariance {m : Nat} (data : Fin m → ℝ) : ℝ :=
  populationMean (fun i => (data i - populationMean data) ^ 2)

/-- The exact population mean computed by the CLI agrees with the real model. -/
theorem rationalPopulationMean_cast {m : Nat} (data : Fin m → ℚ) :
    (rationalPopulationMean data : ℝ) = populationMean (fun i => (data i : ℝ)) := by
  simp [rationalPopulationMean, populationMean]

/-- The exact population variance computed by the CLI agrees with the real model. -/
theorem rationalPopulationVariance_cast {m : Nat} (data : Fin m → ℚ) :
    (rationalPopulationVariance data : ℝ) = populationVariance (fun i => (data i : ℝ)) := by
  simp [rationalPopulationVariance, populationVariance, rationalPopulationMean_cast]

/-- The deterministic average of the observations selected by a sample vector. -/
noncomputable def average {m n : Nat} (data : Fin m → ℝ) (indices : Fin n → Fin m) : ℝ :=
  (∑ i, data (indices i)) / (n : ℝ)

theorem foldValues_sum {m : Nat} (data : Fin m → ℝ) (n : Nat) (initial : ℝ)
    (indices : Fin n → Fin m) :
    Program.foldValues (fun total i => total + data i) n initial indices =
      initial + ∑ i, data (indices i) := by
  induction n generalizing initial with
  | zero => simp [Program.foldValues]
  | succ n ih => simp [Program.foldValues, ih, Fin.sum_univ_succ, add_assoc]

/-- The streaming real estimator is precisely an IID sample followed by
averaging. This is an equality of program syntax. -/
theorem sampleMean_real_eq (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) :
    sampleMean MeanOps.real n hn m hm data =
      (Program.iid n (Program.uniform m hm)).map (average data) := by
  unfold sampleMean
  rw [Program.foldSamples_eq_map_iid, Program.map_comp]
  congr 1
  funext indices
  simp [MeanOps.real, foldValues_sum, average]

/-- The program's output measure is the push-forward of the derived product
measure. Measurability follows from the finite sample space. -/
theorem sampleMean_real_law (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) :
    (sampleMean MeanOps.real n hn m hm data).law.toMeasure =
      (Measure.pi (fun _ : Fin n => (uniformLaw m hm).toMeasure)).map (average data) := by
  rw [sampleMean_real_eq, Program.law_map,
    ← PMF.toMeasure_map (average (n := n) data) (Program.iid n (Program.uniform m hm)).law
      (show Measurable (average (n := n) data) from by stoch_measurability),
    Program.law_iid_toMeasure,
    Program.law_uniform]

/-- Expectation of a single uniform observation. -/
theorem uniform_expectation {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) :
    ∫ i, data i ∂(uniformLaw m hm).toMeasure = populationMean data := by
  rw [PMF.integral_eq_sum]
  simp only [uniformLaw_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    populationMean, div_eq_mul_inv]
  rw [← Finset.mul_sum, mul_comm]

/-- Variance of a single uniform observation. -/
theorem uniform_variance {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) :
    variance data (uniformLaw m hm).toMeasure = populationVariance data := by
  rw [variance_eq_integral (by stoch_measurability), uniform_expectation hm data]
  exact uniform_expectation hm (fun i => (data i - populationMean data) ^ 2)

theorem populationVariance_nonneg {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) :
    0 ≤ populationVariance data := by
  rw [← uniform_variance hm data]
  exact variance_nonneg _ _

private theorem average_eq_mul {m n : Nat} (data : Fin m → ℝ) :
    average (n := n) data = fun indices => (n : ℝ)⁻¹ * ∑ i, data (indices i) := by
  funext indices
  simp [average, div_eq_mul_inv, mul_comm]

/-- Averaging IID observations is unbiased. -/
theorem average_expectation {m : Nat} (n : Nat) (hn : 0 < n) (hm : 0 < m)
    (data : Fin m → ℝ) :
    ∫ indices, average data indices
      ∂(Measure.pi (fun _ : Fin n => (uniformLaw m hm).toMeasure)) = populationMean data := by
  have hcoord (i : Fin n) :
      ∫ indices, data (indices i)
        ∂(Measure.pi (fun _ : Fin n => (uniformLaw m hm).toMeasure)) = populationMean data := by
    have hi :
        ∫ j, data j ∂(Measure.pi (fun _ : Fin n => (uniformLaw m hm).toMeasure)).map
          (fun indices => indices i) =
        ∫ indices, data (indices i)
          ∂(Measure.pi (fun _ : Fin n => (uniformLaw m hm).toMeasure)) :=
      integral_map (measurable_pi_apply i).aemeasurable (by stoch_measurability)
    rw [(measurePreserving_eval (fun _ : Fin n => (uniformLaw m hm).toMeasure) i).map_eq,
      uniform_expectation hm data] at hi
    exact hi.symm
  rw [average_eq_mul, integral_const_mul,
    integral_finsetSum _ (fun _ _ => by stoch_integrability)]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Independence gives the exact `1/n` population-variance rate. -/
theorem average_variance {m : Nat} (n : Nat) (hn : 0 < n) (hm : 0 < m)
    (data : Fin m → ℝ) :
    variance (average data) (Measure.pi (fun _ : Fin n => (uniformLaw m hm).toMeasure)) =
      populationVariance data / (n : ℝ) := by
  have hsum :
      variance (fun indices => ∑ i : Fin n, data (indices i))
        (Measure.pi (fun _ : Fin n => (uniformLaw m hm).toMeasure)) =
      ∑ _i : Fin n, populationVariance data := by
    have h := variance_sum_pi
      (μ := fun _ : Fin n => (uniformLaw m hm).toMeasure)
      (X := fun _ => data) (fun _ => by stoch_integrability)
    have hfun : (∑ i : Fin n, fun indices : Fin n → Fin m => data (indices i)) =
        fun indices => ∑ i : Fin n, data (indices i) := by
      funext indices
      simp only [Finset.sum_apply]
    rw [hfun] at h
    simpa only [uniform_variance hm data] using h
  rw [average_eq_mul, variance_const_mul, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- The actual real program has expectation equal to the population mean. -/
theorem sampleMean_expectation (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) :
    ∫ x, x ∂(sampleMean MeanOps.real n hn m hm data).law.toMeasure = populationMean data := by
  rw [sampleMean_real_law, integral_map (by stoch_measurability) (by fun_prop)]
  exact average_expectation n hn hm data

/-- The actual real program has population variance divided by the sample count. -/
theorem sampleMean_variance (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) :
    variance id (sampleMean MeanOps.real n hn m hm data).law.toMeasure =
      populationVariance data / (n : ℝ) := by
  rw [sampleMean_real_law, variance_map (by fun_prop) (by stoch_measurability)]
  exact average_variance n hn hm data

/-- A concentration bound for the output law of the actual program. -/
theorem sampleMean_chebyshev (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (sampleMean MeanOps.real n hn m hm data).law.toMeasure
        {x | ε ≤ |x - populationMean data|} ≤
      ENNReal.ofReal (populationVariance data / ((n : ℝ) * ε ^ 2)) := by
  rw [sampleMean_real_law,
    Measure.map_apply (by stoch_measurability) (by stoch_measurability)]
  have h := meas_ge_le_variance_div_sq
    (μ := Measure.pi (fun _ : Fin n => (uniformLaw m hm).toMeasure))
    (X := average data) (by stoch_integrability) hε
  simpa only [average_expectation n hn hm data, average_variance n hn hm data, div_div,
    Set.preimage_ofPred_eq] using h

/-- The same bound for the exact executable rational interpretation. -/
theorem sampleMean_rational_chebyshev (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (ε : ℝ) (hε : 0 < ε) :
    (sampleMean MeanOps.rational n hn m hm data).law.toOuterMeasure
        {x | ε ≤ |(x : ℝ) - populationMean (fun i => (data i : ℝ))|} ≤
      ENNReal.ofReal
        (populationVariance (fun i => (data i : ℝ)) / ((n : ℝ) * ε ^ 2)) := by
  have h := sampleMean_chebyshev n hn m hm (fun i => (data i : ℝ)) ε hε
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by stoch_measurability),
    ← sampleMean_rational_real n hn m hm data, Program.law_map,
    PMF.toOuterMeasure_map_apply] at h
  simpa only [Set.preimage_ofPred_eq] using h

/-- The exact capped bound displayed by the runner is a proved bound for the
ideal rational program. -/
theorem rationalDeviationBound_correct (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (ε : ℚ) (hε : 0 < ε) :
    (sampleMean MeanOps.rational n hn m hm data).law.toOuterMeasure
        {x | (ε : ℝ) ≤ |(x : ℝ) - populationMean (fun i => (data i : ℝ))|} ≤
      ENNReal.ofReal (rationalDeviationBound data n ε : ℝ) := by
  have hcast : (rationalDeviationBound data n ε : ℝ) =
      min 1 (populationVariance (fun i => (data i : ℝ)) / ((n : ℝ) * (ε : ℝ) ^ 2)) := by
    simp [rationalDeviationBound, rationalPopulationVariance_cast]
  rw [hcast, ENNReal.ofReal_min, ENNReal.ofReal_one]
  apply le_min
  · calc
      _ ≤ (sampleMean MeanOps.rational n hn m hm data).law.toOuterMeasure Set.univ :=
        OuterMeasure.mono _ (Set.subset_univ _)
      _ = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
  · exact sampleMean_rational_chebyshev n hn m hm data (ε : ℝ) (Rat.cast_pos.mpr hε)

end Stochastic
