-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Gamma.Sum
public import Stochastic.Watermark.Gamma.Bounds
@[expose] public section

namespace Stochastic.IntegerGammaCalibration
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

instance probability (n : Nat) : IsProbabilityMeasure (gammaMeasure ((n : ℝ)+1) 1) :=
  isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)

instance nullSingleton (n : Nat) : NullSingletonClass (gammaMeasure ((n : ℝ)+1) 1) := by
  unfold gammaMeasure
  infer_instance

noncomputable def measure (n : Nat) : Measure ℝ := gammaMeasure ((n : ℝ)+1) 1
instance measure_probability (n : Nat) : IsProbabilityMeasure (measure n) := probability n
instance measure_nullSingleton (n : Nat) : NullSingletonClass (measure n) := nullSingleton n
noncomputable def tail (n : Nat) (x : ℝ) : ℝ := (measure n).real (Ioi x)

noncomputable def formula (n : Nat) (x : ℝ) : ℝ :=
  1-Real.exp (-x)*Stochastic.IntegerGamma.tailPolynomial n x

@[fun_prop] theorem continuous_formula (n : Nat) : Continuous (formula n) := by
  unfold formula Stochastic.IntegerGamma.tailPolynomial
  fun_prop

theorem cdf_formula (n : Nat) (x : ℝ) (hx : 0 ≤ x) : cdf (measure n) x = formula n x :=
  Stochastic.IntegerGamma.gamma_cdf_closed n x hx

theorem cdf_zero (n : Nat) : cdf (measure n) 0 = 0 := by
  change cdf (gammaMeasure ((n : ℝ)+1) 1) 0 = 0
  rw [Stochastic.IntegerGamma.gamma_cdf_integral n 0 (le_refl 0)]
  simp [Stochastic.IntegerGamma.integralTerm]

theorem measure_nonpositive (n : Nat) : measure n (Iic 0) = 0 := by
  rw [← ofReal_cdf,cdf_zero,ENNReal.ofReal_zero]

theorem tail_complement (n : Nat) (x : ℝ) : tail n x = 1-cdf (measure n) x := by
  rw [tail,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,← cdf_eq_real]

theorem tail_nonpositive (n : Nat) (x : ℝ) (hx : x ≤ 0) : tail n x = 1 := by
  have hz : measure n (Iic x) = 0 :=
    measure_mono_null (Iic_subset_Iic.mpr hx) (measure_nonpositive n)
  rw [tail_complement,cdf_eq_real,measureReal_def,hz,ENNReal.toReal_zero,sub_zero]

theorem cdf_strictMonoOn (n : Nat) : StrictMonoOn (cdf (measure n)) (Ici 0) := by
  intro x hx y _hy hxy
  have hcontinuous : Continuous (fun t : ℝ => t^n*Real.exp (-t)) := by fun_prop
  have hpositive : 0 < ∫ t in x..y, t^n*Real.exp (-t) :=
    intervalIntegral.integral_pos hxy hcontinuous.continuousOn
      (fun t ht => mul_nonneg (pow_nonneg (hx.trans ht.1.le) _) (Real.exp_pos _).le)
      ⟨y,right_mem_Icc.mpr hxy.le,mul_pos (pow_pos (hx.trans_lt hxy) _) (Real.exp_pos _)⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcontinuous.intervalIntegrable 0 x (μ := volume))
    (hcontinuous.intervalIntegrable x y (μ := volume))
  have hy : 0 ≤ y := hx.trans hxy.le
  unfold measure
  rw [Stochastic.IntegerGamma.gamma_cdf_integral n x hx,
    Stochastic.IntegerGamma.gamma_cdf_integral n y hy]
  apply div_lt_div_of_pos_right
  · unfold Stochastic.IntegerGamma.integralTerm
    linarith
  · exact_mod_cast Nat.factorial_pos n

theorem cdf_lt_one (n : Nat) (x : ℝ) (hx : 0 ≤ x) : cdf (measure n) x < 1 :=
  (cdf_strictMonoOn n hx (by simp only [mem_Ici]; linarith : x+1 ∈ Ici 0)
    (by linarith : x < x+1)).trans_le (ProbabilityTheory.cdf_le_one _ _)

theorem tail_positive (n : Nat) (x : ℝ) : 0 < tail n x := by
  by_cases hx : 0 ≤ x
  · rw [tail_complement]
    exact sub_pos.mpr (cdf_lt_one n x hx)
  · rw [tail_nonpositive n x (le_of_not_ge hx)]
    norm_num

@[fun_prop] theorem measurable_tail (n : Nat) : Measurable (tail n) := by
  have he : tail n = (fun x => 1-cdf (measure n) x) := funext (tail_complement n)
  rw [he]
  exact measurable_const.sub (monotone_cdf _).measurable

theorem cdf_surjective (n : Nat) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ x, 0 < x ∧ cdf (measure n) x = u := by
  have hhi := (tendsto_cdf_atTop (measure n)).eventually (lt_mem_nhds hu1)
  obtain ⟨b,hb⟩ := hhi.exists
  have hb' : u < cdf (measure n) (max 0 b) :=
    hb.trans_le (monotone_cdf _ (le_max_right 0 b))
  have hc0 : formula n 0 = 0 := by
    rw [← cdf_formula n 0 (le_refl 0),cdf_zero]
  have hcb : formula n (max 0 b) = cdf (measure n) (max 0 b) :=
    (cdf_formula n _ (le_max_left 0 b)).symm
  obtain ⟨x,hx,hxu⟩ := intermediate_value_Icc (le_max_left 0 b)
    (continuous_formula n).continuousOn
    (show u ∈ Icc (formula n 0) (formula n (max 0 b)) by rw [hc0,hcb]; exact ⟨hu0.le,hb'.le⟩)
  have hxpos : 0 < x := by
    by_contra hn
    have hz : x = 0 := le_antisymm (le_of_not_gt hn) hx.1
    rw [hz,hc0] at hxu
    linarith
  exact ⟨x,hxpos,(cdf_formula n x hx.1).trans hxu⟩

/-- The actual integer Gamma survival p-value is calibrated, including both
endpoints. This is a measure identity, not an assumed detector specification. -/
theorem tail_calibrated (n : Nat) (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    measure n {x | tail n x ≤ alpha} = ENNReal.ofReal alpha := by
  by_cases hz : alpha = 0
  · rw [hz]
    have he : {x | tail n x ≤ (0 : ℝ)} = ∅ := by
      ext x
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact not_le.mpr (tail_positive n x)
    rw [he,measure_empty,ENNReal.ofReal_zero]
  by_cases ho : alpha = 1
  · rw [ho]
    have he : {x | tail n x ≤ (1 : ℝ)} = univ := by
      ext x
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      exact measureReal_le_one
    rw [he,measure_univ,ENNReal.ofReal_one]
  have ha0 : 0 < alpha := lt_of_le_of_ne h0 (Ne.symm hz)
  have ha1 : alpha < 1 := lt_of_le_of_ne h1 ho
  obtain ⟨x,hx,hcdf⟩ := cdf_surjective n (1-alpha) (sub_pos.mpr ha1) (by linarith)
  have he : {y | tail n y ≤ alpha} = Ici x := by
    ext y
    change tail n y ≤ alpha ↔ x ≤ y
    rw [tail_complement]
    by_cases hy : 0 ≤ y
    · have ht : alpha = 1-cdf (measure n) x := by rw [hcdf]; ring
      rw [ht,sub_le_sub_iff_left]
      exact (cdf_strictMonoOn n).le_iff_le hx.le hy
    · have hn := tail_nonpositive n y (le_of_not_ge hy)
      rw [tail_complement] at hn
      constructor
      · intro h
        linarith
      · intro h
        exact False.elim ((not_le.mpr hx) (h.trans (le_of_not_ge hy)))
  have hi := measure_congr (Ioi_ae_eq_Ici (μ := measure n) (a := x))
  rw [he,← hi,← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ENNReal.ofReal (tail n x) = ENNReal.ofReal alpha
  rw [tail_complement,hcdf]
  congr 1
  ring

end Stochastic.IntegerGammaCalibration
