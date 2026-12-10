-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEGrid53Down

@[expose] public section

namespace Stochastic.IEEEGrid53.RoundDown

open Numeric.IEEEUnit
open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def floatProgram : Program Float := program.map native

theorem encoded_law : floatProgram.law = IEEEUniform.downFloatProgram.law := by
  simp only [floatProgram,program,IEEEUniform.downFloatProgram,Program.law_map,
    PMF.map_comp,Function.comp_def]

theorem exact_float_comparison :
    ExactTotalVariation IEEEGrid53.floatProgram.law floatProgram.law (discrepancy : ℝ) := by
  rw [IEEEGrid53.floatProgram,floatProgram,Program.law_map,Program.law_map]
  exact exact_comparison.map_injective native IEEEUniform.native_injective

theorem float_reference : floatProgram.law = (EntropyVector.seedProgram 17).law.map IEEEUniform.down :=
  encoded_law.trans IEEEUniform.downFloat_reference

theorem float_law : floatProgram.law.toMeasure =
    Probability.uniformUnit.measure.map IEEEUniform.roundDown := by
  rw [float_reference,IEEEUniform.down_law]

theorem down_cumulative (c : Code) (hc : c.val < oneCode) :
    cumulative program.law c = (ticks (c.val+1) : ℝ)/2^1074 := by
  classical
  unfold cumulative program IEEEUniform.downCodeProgram
  rw [Program.law_map,Program.law_map,Program.law_map,Program.law_uniform,
    PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  change ((((uniformLaw IEEEUniform.downPartition.total IEEEUniform.downPartition.total_positive).map
    IEEEUniform.downPartition.native).toOuterMeasure
      {i : Fin IEEEUniform.downPartition.cells | i.val ≤ c.val}).toReal) = _
  have he : {i : Fin IEEEUniform.downPartition.cells | i.val ≤ c.val} =
      {i | i.val < c.val+1} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    omega
  rw [he]
  have h := FiniteCDF.partition_prefix IEEEUniform.downPartition (c.val+1)
    (by change c.val+1 ≤ oneCode; omega)
  rw [h]
  change ((ticks (c.val+1) : ENNReal)/(2^1074 : Nat)).toReal = _
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat,Nat.cast_pow,Nat.cast_ofNat]

theorem cuts_between_grid (c : Code) (hc : c.val < oneCode) :
    (ticks c.val/2^1021)*2^1021+1 ≤ ticks (c.val+1) ∧
      ticks (c.val+1) ≤ (ticks c.val/2^1021+1)*2^1021 := by
  have hsucc := ticks_strictMono (Nat.lt_succ_self c.val)
  simp only [Nat.succ_eq_add_one] at hsucc
  constructor
  · apply Nat.succ_le_iff.mpr
    exact (Nat.div_mul_le_self _ _).trans_lt hsucc
  · exact next_ticks_le_grid c hc

def kolmogorovDiscrepancy : ℚ := 1/2^53-1/2^1074

theorem kolmogorov_positive : 0 < kolmogorovDiscrepancy := by
  with_unfolding_all decide

theorem rescale (x : ℝ) : x/2^53 = x*2^1021/2^1074 := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [show (2 : ℝ)^1074 = 2^53*2^1021 by rw [← pow_add]]
  ring

theorem kolmogorov_ratio : (kolmogorovDiscrepancy : ℝ) = (2^1021-1)/2^1074 := by
  simp only [kolmogorovDiscrepancy,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat]
  rw [rescale,← sub_div,one_mul]

theorem interior_cumulative_bounds (c : Code) (hc : c.val < oneCode) :
    0 ≤ cumulative IEEEGrid53.program.law c-cumulative program.law c ∧
      cumulative IEEEGrid53.program.law c-cumulative program.law c ≤ (kolmogorovDiscrepancy : ℝ) := by
  have hcut := cuts_between_grid c hc
  have hlower : ((ticks c.val/2^1021 : Nat) : ℝ)*2^1021+1 ≤ (ticks (c.val+1) : ℝ) := by
    exact_mod_cast hcut.1
  have hupper : (ticks (c.val+1) : ℝ) ≤ (((ticks c.val/2^1021 : Nat) : ℝ)+1)*2^1021 := by
    exact_mod_cast hcut.2
  rw [grid_cumulative,down_cumulative c hc,Nat.min_eq_right (grid_prefix_bound c hc),
    Nat.cast_add,Nat.cast_one,rescale,← sub_div,kolmogorov_ratio]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hupper) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have he : ((((ticks c.val/2^1021 : Nat) : ℝ)+1)*2^1021-(ticks (c.val+1) : ℝ)) =
        2^1021-((ticks (c.val+1) : ℝ)-((ticks c.val/2^1021 : Nat) : ℝ)*2^1021) := by ring
    rw [he]
    exact sub_le_sub_left (by linarith) _

theorem cumulative_bounds (c : Code) :
    0 ≤ cumulative IEEEGrid53.program.law c-cumulative program.law c ∧
      cumulative IEEEGrid53.program.law c-cumulative program.law c ≤ (kolmogorovDiscrepancy : ℝ) := by
  by_cases hc : c.val < oneCode
  · exact interior_cumulative_bounds c hc
  · have he : c.val = oneCode := by have hi := c.isLt; omega
    rw [cumulative_max _ c he,cumulative_max _ c he,sub_self]
    exact ⟨le_refl _,le_of_lt (by exact_mod_cast kolmogorov_positive)⟩

theorem zero_cumulative_difference :
    cumulative IEEEGrid53.program.law 0-cumulative program.law 0 = (kolmogorovDiscrepancy : ℝ) := by
  rw [grid_cumulative,down_cumulative _ (by decide),Fin.val_zero,ticks_zero,
    Nat.zero_div,Nat.zero_add,Nat.min_eq_right (by decide : 1 ≤ (2 : Nat)^53)]
  have ht : ticks 1 = 1 := by with_unfolding_all decide
  rw [ht]
  simp only [Nat.cast_one,kolmogorovDiscrepancy,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat]

theorem real_cdf_bounds (x : ℝ) :
    0 ≤ realCDF IEEEGrid53.floatProgram.law x-realCDF floatProgram.law x ∧
      realCDF IEEEGrid53.floatProgram.law x-realCDF floatProgram.law x ≤ (kolmogorovDiscrepancy : ℝ) := by
  simp only [IEEEGrid53.floatProgram,floatProgram,Program.law_map,realCDF_encoding]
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
    have hp : (IEEEGrid53.program.law.toOuterMeasure ∅).toReal = 0 := by simp
    have hq : (program.law.toOuterMeasure ∅).toReal = 0 := by simp
    rw [hp,hq,sub_self]
    exact ⟨le_refl _,le_of_lt (by exact_mod_cast kolmogorov_positive)⟩

theorem zero_real_cdf_difference :
    realCDF IEEEGrid53.floatProgram.law 0-realCDF floatProgram.law 0 = (kolmogorovDiscrepancy : ℝ) := by
  simp only [IEEEGrid53.floatProgram,floatProgram,Program.law_map,realCDF_encoding]
  have he : {i : Code | (value i : ℝ) ≤ 0} = {i | i ≤ (0 : Code)} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hi
      have hr : value i ≤ value (0 : Code) := by rw [value_zero]; exact_mod_cast hi
      exact value_strictMono.le_iff_le.mp hr
    · intro hi
      have hr := value_strictMono.monotone hi
      rw [value_zero] at hr
      exact_mod_cast hr
  rw [he]
  exact zero_cumulative_difference

theorem sharp_float_cdf :
    (∀ x : ℝ, |realCDF IEEEGrid53.floatProgram.law x-realCDF floatProgram.law x| ≤
      (kolmogorovDiscrepancy : ℝ)) ∧
    |realCDF IEEEGrid53.floatProgram.law 0-realCDF floatProgram.law 0| = (kolmogorovDiscrepancy : ℝ) := by
  constructor
  · intro x
    rw [abs_of_nonneg (real_cdf_bounds x).1]
    exact (real_cdf_bounds x).2
  · rw [zero_real_cdf_difference,abs_of_nonneg (by exact_mod_cast kolmogorov_positive.le)]

end Stochastic.IEEEGrid53.RoundDown
