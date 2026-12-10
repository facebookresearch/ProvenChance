-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEGrid53TV
public import Stochastic.Statistics.FiniteCDF

@[expose] public section

/-! Sharp Kolmogorov comparison of the native 53-bit grid and correctly rounded uniform sampling. The bound applies to every real threshold and is attained at zero. -/

namespace Stochastic.IEEEGrid53

open Numeric.IEEEUnit
open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ticket_ticks (t : Fin (2^53)) :
    ticks (code (ticketEquiv t)).val = t.val*2^1021 := by
  have ht : ticket (ticketEquiv t) = t := ticketEquiv.left_inv t
  cases hs : ticketEquiv t with
  | none =>
    simp only [hs,ticket,Fin.ext_iff,Fin.val_zero] at ht
    simp only [code,Fin.val_mk,ticks_zero,← ht,Nat.zero_mul]
  | some pair =>
    rcases pair with ⟨level,fraction⟩
    simp only [hs,ticket,Fin.ext_iff] at ht
    rw [code,point_ticks,ht]

theorem ticket_le (t : Fin (2^53)) (c : Code) :
    code (ticketEquiv t) ≤ c ↔ t.val < ticks c.val/2^1021+1 := by
  rw [Fin.le_def,← ticks_strictMono.le_iff_le,ticket_ticks,
    ← Nat.le_div_iff_mul_le (Nat.two_pow_pos 1021)]
  omega

noncomputable def cumulative (p : PMF Code) (c : Code) : ℝ :=
  (p.toOuterMeasure {i | i ≤ c}).toReal

theorem grid_cumulative (c : Code) : cumulative program.law c =
    ((min (2^53) (ticks c.val/2^1021+1) : Nat) : ℝ)/2^53 := by
  classical
  unfold cumulative program
  rw [Program.law_map,Program.law_uniform,PMF.toOuterMeasure_map_apply]
  have he : (fun t : Fin (2^53) => code (ticketEquiv t)) ⁻¹' {i | i ≤ c} =
      {t | t.val < ticks c.val/2^1021+1} := by
    ext t
    exact ticket_le t c
  rw [he,FiniteCDF.uniform_prefix,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat]

theorem nearest_cumulative (c : Code) : cumulative nearestProgram.law c =
    (IEEEUniform.nearestCut (c.val+1) : ℝ)/2^1075 := by
  classical
  unfold cumulative nearestProgram
  rw [Program.law_map,Program.law_uniform]
  have he : {i : Code | i ≤ c} = {i | i.val < c.val+1} := by
    ext i
    simp only [Set.mem_ofPred_eq,Fin.le_def]
    omega
  rw [he]
  have h := FiniteCDF.partition_prefix IEEEUniform.nearestPartition (c.val+1)
    (Nat.succ_le_of_lt c.isLt)
  change ((uniformLaw (2^1075) (Nat.two_pow_pos 1075)).map IEEEUniform.nearestCode).toOuterMeasure
    {i | i.val < c.val+1} = (IEEEUniform.nearestCut (c.val+1) : ENNReal)/(2^1075 : Nat) at h
  rw [h,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    Nat.cast_pow,Nat.cast_ofNat]

theorem grid_prefix_bound (c : Code) (hc : c.val < oneCode) :
    ticks c.val/2^1021+1 ≤ (2 : Nat)^53 := by
  have ht := ticks_strictMono hc
  rw [ticks_one] at ht
  have hp : (2 : Nat)^1074 = 2^53*2^1021 := by rw [← pow_add]
  rw [hp] at ht
  have hdiv := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 1021)).mpr ht
  omega

theorem next_ticks_le_grid (c : Code) (hc : c.val < oneCode) :
    ticks (c.val+1) ≤ (ticks c.val/2^1021+1)*2^1021 := by
  let k := ticks c.val/2^1021+1
  have hk : k ≤ (2 : Nat)^53 := grid_prefix_bound c hc
  have ht : ticks c.val < k*2^1021 := by
    have hmod := Nat.mod_lt (ticks c.val) (Nat.two_pow_pos 1021)
    have hsum := Nat.mod_add_div (ticks c.val) (2^1021)
    dsimp only [k]
    omega
  by_cases hsmall : k < (2 : Nat)^53
  · let t : Fin (2^53) := ⟨k,hsmall⟩
    have hcode : c.val < (code (ticketEquiv t)).val := by
      apply ticks_strictMono.lt_iff_lt.mp
      rw [ticket_ticks]
      exact ht
    exact (ticks_strictMono.monotone (by omega : c.val+1 ≤ (code (ticketEquiv t)).val)).trans_eq
      (ticket_ticks t)
  · have heq : k = (2 : Nat)^53 := by omega
    have hp : (2 : Nat)^1074 = 2^53*2^1021 := by rw [← pow_add]
    have hbound : ticks (c.val+1) ≤ k*2^1021 := by
      rw [heq,← hp]
      exact ticks_le_one (by omega)
    exact hbound

theorem cut_between_grid (c : Code) (hc : c.val < oneCode) :
    (ticks c.val/2^1021)*2^1022+1 ≤ IEEEUniform.nearestCut (c.val+1) ∧
      IEEEUniform.nearestCut (c.val+1) ≤ (ticks c.val/2^1021+1)*2^1022 := by
  have hsucc := ticks_strictMono (Nat.lt_succ_self c.val)
  simp only [Nat.succ_eq_add_one] at hsucc
  have hnext := next_ticks_le_grid c hc
  have hmod := Nat.mod_add_div (ticks c.val) (2^1021)
  have hpow : (2 : Nat)^1022 = 2*2^1021 := by rw [pow_succ,Nat.mul_comm]
  have hzero : c.val+1 ≠ 0 := by omega
  have hone : c.val+1 ≤ oneCode := by omega
  simp only [IEEEUniform.nearestCut,hzero,hone,↓reduceIte,Nat.add_sub_cancel_right]
  rw [hpow]
  constructor <;> omega

def kolmogorovDiscrepancy : ℚ := 1/2^53-1/2^1075

theorem kolmogorov_positive : 0 < kolmogorovDiscrepancy := by
  with_unfolding_all decide

theorem rescale (x : ℝ) : x/2^53 = x*2^1022/2^1075 := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [show (2 : ℝ)^1075 = 2^53*2^1022 by rw [← pow_add]]
  ring

theorem kolmogorov_ratio : (kolmogorovDiscrepancy : ℝ) = (2^1022-1)/2^1075 := by
  simp only [kolmogorovDiscrepancy,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat]
  rw [rescale,← sub_div,one_mul]

theorem interior_cumulative_bounds (c : Code) (hc : c.val < oneCode) :
    0 ≤ cumulative program.law c-cumulative nearestProgram.law c ∧
      cumulative program.law c-cumulative nearestProgram.law c ≤ (kolmogorovDiscrepancy : ℝ) := by
  have hcut := cut_between_grid c hc
  have hlower : ((ticks c.val/2^1021 : Nat) : ℝ)*2^1022+1 ≤
      (IEEEUniform.nearestCut (c.val+1) : ℝ) := by exact_mod_cast hcut.1
  have hupper : (IEEEUniform.nearestCut (c.val+1) : ℝ) ≤
      (((ticks c.val/2^1021 : Nat) : ℝ)+1)*2^1022 := by exact_mod_cast hcut.2
  rw [grid_cumulative,nearest_cumulative,Nat.min_eq_right (grid_prefix_bound c hc),
    Nat.cast_add,Nat.cast_one,rescale,← sub_div,kolmogorov_ratio]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hupper) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have he : ((((ticks c.val/2^1021 : Nat) : ℝ)+1)*2^1022-
        (IEEEUniform.nearestCut (c.val+1) : ℝ)) =
        2^1022-((IEEEUniform.nearestCut (c.val+1) : ℝ)-
          ((ticks c.val/2^1021 : Nat) : ℝ)*2^1022) := by ring
    rw [he]
    exact sub_le_sub_left (by linarith) _

theorem cumulative_max (p : PMF Code) (c : Code) (hc : c.val = oneCode) :
    cumulative p c = 1 := by
  have he : {i : Code | i ≤ c} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true,Fin.le_def,hc]
    have hi := i.isLt
    omega
  rw [cumulative,he,PMF.toOuterMeasure_apply,Set.indicator_univ,p.tsum_coe,ENNReal.toReal_one]

theorem cumulative_bounds (c : Code) :
    0 ≤ cumulative program.law c-cumulative nearestProgram.law c ∧
      cumulative program.law c-cumulative nearestProgram.law c ≤ (kolmogorovDiscrepancy : ℝ) := by
  by_cases hc : c.val < oneCode
  · exact interior_cumulative_bounds c hc
  · have he : c.val = oneCode := by have hi := c.isLt; omega
    rw [cumulative_max _ c he,cumulative_max _ c he,sub_self]
    exact ⟨le_refl _,le_of_lt (by exact_mod_cast kolmogorov_positive)⟩

theorem zero_cumulative_difference :
    cumulative program.law 0-cumulative nearestProgram.law 0 = (kolmogorovDiscrepancy : ℝ) := by
  have hcut : IEEEUniform.nearestCut 1 = 1 := by with_unfolding_all decide
  rw [grid_cumulative,nearest_cumulative,Fin.val_zero,ticks_zero,Nat.zero_div,Nat.zero_add,
    Nat.min_eq_right (by decide : 1 ≤ (2 : Nat)^53),hcut]
  simp only [Nat.cast_one,kolmogorovDiscrepancy,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat]

theorem sharp_code_cdf :
    (∀ c : Code, |cumulative program.law c-cumulative nearestProgram.law c| ≤
      (kolmogorovDiscrepancy : ℝ)) ∧
    |cumulative program.law 0-cumulative nearestProgram.law 0| = (kolmogorovDiscrepancy : ℝ) := by
  constructor
  · intro c
    rw [abs_of_nonneg (cumulative_bounds c).1]
    exact (cumulative_bounds c).2
  · rw [zero_cumulative_difference,abs_of_nonneg (by exact_mod_cast kolmogorov_positive.le)]

noncomputable def realCDF (p : PMF Float) (x : ℝ) : ℝ :=
  (p.toOuterMeasure {f | (Numeric.IEEE.observed f : ℝ) ≤ x}).toReal

theorem realCDF_encoding (p : PMF Code) (x : ℝ) :
    realCDF (p.map native) x = (p.toOuterMeasure {c | (value c : ℝ) ≤ x}).toReal := by
  rw [realCDF,PMF.toOuterMeasure_map_apply]
  congr 2
  ext c
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,observed]

theorem value_zero : value (0 : Code) = 0 := by
  rw [value,Fin.val_zero,ticks_zero,Nat.cast_zero,zero_div]

theorem real_prefix (x : ℝ) (hx : 0 ≤ x) :
    ∃ c : Code, {i | (value i : ℝ) ≤ x} = {i | i ≤ c} := by
  apply FiniteCDF.ordered_prefix (fun i : Code => (value i : ℝ))
    (fun a b hi => by
      change (value a : ℝ) ≤ (value b : ℝ)
      exact_mod_cast value_strictMono.monotone hi) x
  refine ⟨0,?_⟩
  simpa only [value_zero,Rat.cast_zero] using hx

theorem real_cdf_bounds (x : ℝ) :
    0 ≤ realCDF floatProgram.law x-realCDF nearestFloatProgram.law x ∧
      realCDF floatProgram.law x-realCDF nearestFloatProgram.law x ≤ (kolmogorovDiscrepancy : ℝ) := by
  simp only [floatProgram,nearestFloatProgram,Program.law_map,realCDF_encoding]
  by_cases hx : 0 ≤ x
  · obtain ⟨c,he⟩ := real_prefix x hx
    rw [he]
    exact cumulative_bounds c
  · have he : {i : Code | (value i : ℝ) ≤ x} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      have hi : (0 : ℝ) ≤ value i := by exact_mod_cast value_nonnegative i
      linarith
    rw [he]
    have hp : (program.law.toOuterMeasure ∅).toReal = 0 := by simp
    have hq : (nearestProgram.law.toOuterMeasure ∅).toReal = 0 := by simp
    rw [hp,hq,sub_self]
    exact ⟨le_refl _,le_of_lt (by exact_mod_cast kolmogorov_positive)⟩

theorem zero_real_cdf_difference :
    realCDF floatProgram.law 0-realCDF nearestFloatProgram.law 0 = (kolmogorovDiscrepancy : ℝ) := by
  simp only [floatProgram,nearestFloatProgram,Program.law_map,realCDF_encoding]
  have he : {i : Code | (value i : ℝ) ≤ 0} = {i | i ≤ (0 : Code)} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hi
      have hr : value i ≤ value (0 : Code) := by
        rw [value_zero]
        exact_mod_cast hi
      exact value_strictMono.le_iff_le.mp hr
    · intro hi
      have hr := value_strictMono.monotone hi
      rw [value_zero] at hr
      exact_mod_cast hr
  rw [he]
  exact zero_cumulative_difference

theorem sharp_float_cdf :
    (∀ x : ℝ, |realCDF floatProgram.law x-realCDF nearestFloatProgram.law x| ≤
      (kolmogorovDiscrepancy : ℝ)) ∧
    |realCDF floatProgram.law 0-realCDF nearestFloatProgram.law 0| = (kolmogorovDiscrepancy : ℝ) := by
  constructor
  · intro x
    rw [abs_of_nonneg (real_cdf_bounds x).1]
    exact (real_cdf_bounds x).2
  · rw [zero_real_cdf_difference,abs_of_nonneg (by exact_mod_cast kolmogorov_positive.le)]

end Stochastic.IEEEGrid53
