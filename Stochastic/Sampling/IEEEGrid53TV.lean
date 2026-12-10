-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEGrid53Mass
public import Stochastic.Sampling.IEEENearestEven
public import Stochastic.Statistics.FiniteVariation

@[expose] public section

/-! Sharp total-variation comparison of the 53-bit grid with correctly rounded uniform sampling. -/

namespace Stochastic.IEEEGrid53

open Numeric.IEEEUnit
open scoped BigOperators ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def reachable : Set Code := Set.range code

theorem outside_mass (value : Code) (h : value ∉ reachable) : program.law value = 0 := by
  classical
  rw [program,Program.law_map,PMF.map_apply]
  calc
    _ = ∑' (_ : Fin (2^53)), (0 : ENNReal) :=
      tsum_congr (fun ticket => ite_eq_right (fun he => h ⟨ticketEquiv ticket,he.symm⟩))
    _ = 0 := tsum_zero

theorem width_le (level : Fin 53) (fraction : Fin (2^level.val)) :
    IEEEUniform.nearestCut ((pointCode level fraction).val+1)-
      IEEEUniform.nearestCut (pointCode level fraction).val ≤ (2 : Nat)^1022 := by
  rw [point_nearest_width]
  have hpow : (2 : Nat)^(970+level.val) ≤ 2^1022 :=
    pow_le_pow_right₀ (by decide) (by have h := level.isLt; omega)
  by_cases hz : fraction.val = 0
  · simp only [hz,↓reduceIte]
    apply le_trans _ hpow
    have he : 970+level.val = 968+level.val+2 := by omega
    have hm : (2 : Nat)^(970+level.val) = 2^(968+level.val)*4 := by
      rw [he]
      exact (pow_add 2 (968+level.val) 2).trans
        (congrArg (fun n => 2^(968+level.val)*n) (by decide : (2 : Nat)^2 = 4))
    rw [hm,Nat.mul_comm _ 4]
    exact Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)
  · simpa only [hz,↓reduceIte] using hpow

theorem nearest_le_grid (value : Site) :
    (nearestProgram.law (code value)).toReal ≤ (program.law (code value)).toReal := by
  rw [grid_mass,inv_pow]
  have hratio : (2 : ℝ)^1022/(2^1075) = (2^53 : ℝ)⁻¹ := by
    have hd : (2 : ℝ)^1075 = 2^1022*2^53 := by rw [← pow_add]
    rw [hd]
    field_simp
  rw [← hratio,nearest_mass]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hwidth : IEEEUniform.nearestCut ((code value).val+1)-
      IEEEUniform.nearestCut (code value).val ≤ (2 : Nat)^1022 := by
    cases value with
    | none => norm_num [code,IEEEUniform.nearestCut,ticks,significands,oneCode]
    | some pair => exact width_le pair.1 pair.2
  exact_mod_cast hwidth

theorem event_nearest_reachable :
    FiniteVariation.event nearestProgram.law reachable = nearestOnGrid := by
  classical
  have hs : (Finset.univ : Finset Code).filter (fun value => value ∈ reachable) =
      (Finset.univ : Finset Site).image code := by
    ext value
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,true_and,reachable,Set.mem_range]
  unfold FiniteVariation.event
  have hsum : (∑ value : Code, reachable.indicator (FiniteVariation.atom nearestProgram.law) value) =
      ∑ value ∈ (Finset.univ : Finset Code).filter (fun value => value ∈ reachable),
        FiniteVariation.atom nearestProgram.law value := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro value _
    by_cases h : value ∈ reachable
    · simp only [Set.indicator_of_mem h,h,↓reduceIte]
    · simp only [Set.indicator_of_notMem h,h,↓reduceIte]
  rw [hsum,hs,Finset.sum_image (fun _ _ _ _ h => code_injective h)]
  rfl

def discrepancy : ℚ := 1/3+1/2^54+1/(3*2^107)-1/2^1075

theorem distance_exact : FiniteVariation.distance program.law nearestProgram.law = (discrepancy : ℝ) := by
  rw [FiniteVariation.support_distance program.law nearestProgram.law reachable
    (fun value h => by rw [FiniteVariation.atom,outside_mass value h,ENNReal.toReal_zero])
    (by intro value h; obtain ⟨site,rfl⟩ := h; exact nearest_le_grid site),
    event_nearest_reachable,nearestOnGrid_exact]
  simp only [discrepancy,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_mul,← one_div]
  ring

theorem exact_comparison : ExactTotalVariation program.law nearestProgram.law (discrepancy : ℝ) := by
  rw [← distance_exact]
  exact FiniteVariation.exact _ _

def nearestFloatProgram : Program Float := nearestProgram.map native

theorem exact_float_comparison :
    ExactTotalVariation floatProgram.law nearestFloatProgram.law (discrepancy : ℝ) := by
  rw [floatProgram,nearestFloatProgram,Program.law_map,Program.law_map]
  exact exact_comparison.map_injective native IEEEUniform.native_injective

theorem nearestFloat_reference : nearestFloatProgram.law =
    (EntropyVector.seedProgram 17).law.map IEEEUniform.nearest := by
  have h := congrArg (fun law : PMF (Fin (2^1075)) => law.map
    (fun ticket => native (IEEEUniform.nearestCode ticket)))
      (EntropyBits.ticket_law (n := 17) 1075 (by decide))
  simp only [PMF.map_comp,Function.comp_def] at h
  unfold nearestFloatProgram nearestProgram
  rw [Program.law_map,Program.law_map,PMF.map_comp]
  exact h.symm

theorem nearestFloat_law : nearestFloatProgram.law.toMeasure =
    Probability.uniformUnit.measure.map IEEEUniform.roundNearestEven := by
  rw [nearestFloat_reference,IEEEUniform.nearest_even_law]

theorem discrepancy_bounds : (1/3 : ℚ) < discrepancy ∧ discrepancy < 1/3+1/2^53 := by
  with_unfolding_all decide

end Stochastic.IEEEGrid53
