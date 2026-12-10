-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! Exact mean, variance and tail bounds for independent repetitions.
Applications derive this product law from their whole-word block codec;
uniform marginal seeds alone are never used to infer independent rows. -/

namespace Stochastic.IIDAverage

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ}

noncomputable def value (n : Nat) (f : Ω → ℝ) (values : Fin n → Ω) : ℝ :=
  (n : ℝ)⁻¹*∑ i : Fin n, f (values i)

theorem coordinate_integral (hf : AEStronglyMeasurable f P) {n : Nat} (i : Fin n) :
    (∫ values, f (values i) ∂Measure.pi (fun _ : Fin n => P)) = ∫ omega, f omega ∂P := by
  have hp := measurePreserving_eval (fun _ : Fin n => P) i
  have hm : AEStronglyMeasurable f ((Measure.pi (fun _ : Fin n => P)).map (fun values => values i)) :=
    hp.map_eq.symm ▸ hf
  have h := integral_map hp.aemeasurable hm
  rw [hp.map_eq] at h
  exact h.symm

theorem memLp (hf : MemLp f 2 P) (n : Nat) :
    MemLp (value n f) 2 (Measure.pi (fun _ : Fin n => P)) := by
  exact (memLp_finsetSum _ (fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i))).const_mul _

theorem mean (hf : MemLp f 2 P) (n : Nat) (hn : 0 < n) :
    (∫ values, value n f values ∂Measure.pi (fun _ : Fin n => P)) = ∫ omega, f omega ∂P := by
  unfold value
  rw [integral_const_mul,integral_finsetSum]
  · simp_rw [coordinate_integral hf.aestronglyMeasurable]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]
  · exact fun i _ => (hf.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => P) i)).integrable (by norm_num)

theorem variance (hf : MemLp f 2 P) (n : Nat) (hn : 0 < n) :
    ProbabilityTheory.variance (value n f) (Measure.pi (fun _ : Fin n => P)) =
      ProbabilityTheory.variance f P/(n : ℝ) := by
  unfold value
  rw [variance_const_mul]
  have hs : ProbabilityTheory.variance (fun values : Fin n → Ω => ∑ i : Fin n, f (values i))
      (Measure.pi (fun _ : Fin n => P)) = (n : ℝ)*ProbabilityTheory.variance f P := by
    have h := variance_sum_pi (fun _ : Fin n => hf)
    have he : (∑ i : Fin n, fun values : Fin n → Ω => f (values i)) =
        fun values => ∑ i : Fin n, f (values i) := by
      funext values
      simp only [Finset.sum_apply]
    rw [he] at h
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  rw [hs]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem tail (hf : MemLp f 2 P) (n : Nat) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => P)) {values |
      t ≤ |value n f values-(∫ omega, f omega ∂P)|} ≤
      ENNReal.ofReal (ProbabilityTheory.variance f P/((n : ℝ)*t^2)) := by
  have h := meas_ge_le_variance_div_sq (memLp hf n) ht
  rw [mean hf n hn,variance hf n hn] at h
  simpa only [div_div] using h

end Stochastic.IIDAverage
