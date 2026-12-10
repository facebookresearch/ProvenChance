-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Gamma.Convolution
public import Stochastic.Dependency.Conditional
public import Stochastic.Sampling.Exponential.CDF
@[expose] public section

namespace Stochastic.IntegerGammaSum
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def source : Measure (Nat → ℝ) :=
  Measure.infinitePi (fun _ : Nat => expMeasure 1)

noncomputable def prefixSum (n : Nat) (tape : Nat → ℝ) : ℝ := ∑ i : Fin n, tape i.val

@[fun_prop] theorem measurable_prefixSum (n : Nat) : Measurable (prefixSum n) := by
  unfold prefixSum
  fun_prop

theorem prefixSum_succ (n : Nat) (tape : Nat → ℝ) :
    prefixSum (n+1) tape = prefixSum n tape+tape n := by
  simp only [prefixSum,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last]

theorem next_independent (n : Nat) :
    IndepFun (prefixSum n) (fun tape : Nat → ℝ => tape n) source := by
  have h := Stochastic.FootprintValue.fresh_history n (fun _ : Nat => expMeasure 1)
  have composed := h.symm.comp
    (show Measurable (fun values : Fin n → ℝ => ∑ i, values i) by fun_prop) measurable_id
  simpa only [source,prefixSum,Function.comp_def,id_eq] using! composed

theorem coordinate_law (n : Nat) : source.map (fun tape => tape n) = expMeasure 1 :=
  Measure.infinitePi_map_eval _ n

/-- Every finite sum of fresh rate-one exponential scores has Mathlib's
actual integer-shape Gamma law, derived from independence and convolution. -/
theorem positive_sum_law (n : Nat) :
    source.map (prefixSum (n+1)) = gammaMeasure ((n : ℝ)+1) 1 := by
  induction n with
  | zero =>
      have hp : prefixSum 1 = (fun tape : Nat → ℝ => tape 0) := by
        funext tape
        simp only [prefixSum,Fin.sum_univ_one,Fin.val_zero]
      rw [hp]
      simpa only [expMeasure,Nat.cast_zero,zero_add] using coordinate_law 0
  | succ n ih =>
      have he : prefixSum ((n+1)+1) = prefixSum (n+1)+(fun tape : Nat → ℝ => tape (n+1)) := by
        funext tape
        exact prefixSum_succ (n+1) tape
      rw [he,(next_independent (n+1)).map_add_eq_map_conv_map₀'
        (measurable_prefixSum (n+1)).aemeasurable (measurable_pi_apply (n+1)).aemeasurable,
        ih,coordinate_law,Stochastic.IntegerGamma.gamma_convolution_exp n]
      · rw [ih]
        let : IsProbabilityMeasure (gammaMeasure ((n : ℝ)+1) 1) :=
          isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
        infer_instance
      · rw [coordinate_law]
        infer_instance

noncomputable def uniformSource : Measure (Nat → ℝ) :=
  Measure.infinitePi (fun _ : Nat => Stochastic.Probability.uniformUnit.measure)

@[fun_prop] theorem measurable_quantile : Measurable Stochastic.ExponentialCDF.quantile := by
  unfold Stochastic.ExponentialCDF.quantile
  fun_prop

theorem quantile_law : Stochastic.Probability.uniformUnit.measure.map Stochastic.ExponentialCDF.quantile = expMeasure 1 := by
  rw [← Stochastic.ExponentialCDF.uniform_law,Measure.map_map measurable_quantile Stochastic.ExponentialCDF.cdf_measurable]
  have inverse : Stochastic.ExponentialCDF.quantile ∘ Stochastic.ExponentialCDF.cdf = id := by
    funext x
    unfold Stochastic.ExponentialCDF.quantile Stochastic.ExponentialCDF.cdf
    simp only [Function.comp_apply,id_eq]
    have he : 1-(1-Real.exp (-x)) = Real.exp (-x) := by ring
    rw [he,Real.log_exp,neg_neg]
  rw [inverse,Measure.map_id]

/-- The exponential-score law is obtained from independent uniform tickets;
no Gamma or exponential law is installed as a detector axiom. -/
theorem uniform_score_sum_law (n : Nat) :
    uniformSource.map (fun tape => ∑ i : Fin (n+1), Stochastic.ExponentialCDF.quantile (tape i.val)) =
      gammaMeasure ((n : ℝ)+1) 1 := by
  have transform : uniformSource.map (fun tape i => Stochastic.ExponentialCDF.quantile (tape i)) = source := by
    rw [uniformSource,Measure.infinitePi_map_pi _ (fun _ => measurable_quantile)]
    simp_rw [quantile_law]
    rfl
  have h := congrArg (fun measure => measure.map (prefixSum (n+1))) transform
  rw [Measure.map_map (measurable_prefixSum (n+1)) (by fun_prop),positive_sum_law] at h
  simpa only [prefixSum,Function.comp_def] using! h

end Stochastic.IntegerGammaSum
