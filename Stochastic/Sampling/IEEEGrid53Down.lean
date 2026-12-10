-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEGrid53CDF
public import Stochastic.Sampling.IEEEUniformMass

@[expose] public section

namespace Stochastic.IEEEGrid53.RoundDown

open Numeric.IEEEUnit
open scoped BigOperators ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def program : Program Code :=
  IEEEUniform.downCodeProgram.map (fun c => c.castLE (Nat.le_succ oneCode))

theorem cast_injective : Function.Injective
    (fun c : Fin oneCode => c.castLE (Nat.le_succ oneCode)) := by
  intro a b h
  exact Fin.ext (congrArg (fun c : Code => c.val) h)

theorem mass (c : Code) (hc : c.val < oneCode) :
    (program.law c).toReal = (2 : ℝ)^(c.val/significands-1)/2^1074 := by
  let a : Fin oneCode := ⟨c.val,hc⟩
  have he : a.castLE (Nat.le_succ oneCode) = c := Fin.ext rfl
  have hm := mapped_mass IEEEUniform.downCodeProgram.law
    (fun c : Fin oneCode => c.castLE (Nat.le_succ oneCode)) cast_injective a
  rw [he,IEEEUniform.down_code_mass] at hm
  rw [program,Program.law_map,hm]
  simp only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  rfl

theorem zero_mass : (program.law (code none)).toReal = (2⁻¹ : ℝ)^1074 := by
  rw [mass _ (by decide)]
  simp only [code,Nat.zero_div,Nat.zero_sub,pow_zero,one_div,inv_pow]

theorem point_lt (level : Fin 53) (fraction : Fin (2^level.val)) :
    (pointCode level fraction).val < oneCode := by
  have hf := fraction_lt level fraction
  have hl := level.isLt
  have hp : 0 < significands := by decide
  have he : 970+level.val ≤ 1022 := by omega
  change (970+level.val)*significands+fraction.val*stepSize level < 1023*significands
  nlinarith

theorem point_mass (level : Fin 53) (fraction : Fin (2^level.val)) :
    (program.law (pointCode level fraction)).toReal = (2 : ℝ)^(969+level.val)/2^1074 := by
  rw [mass _ (point_lt level fraction),point_high]
  congr 2
  omega

theorem level_mass (level : Fin 53) :
    (∑ fraction : Fin (2^level.val), (program.law (pointCode level fraction)).toReal) =
      (2 : ℝ)^969*4^level.val/2^1074 := by
  simp_rw [point_mass]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have h4 : (4 : ℝ)^level.val = ((2 : ℝ)^level.val)^2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,← pow_mul,Nat.mul_comm 2 level.val,pow_mul]
  rw [h4]
  ring

noncomputable def onGrid : ℝ := ∑ site : Site, (program.law (code site)).toReal

theorem onGrid_exact : onGrid = (2 : ℝ)/3-(2⁻¹^105)/3+2⁻¹^1074 := by
  unfold onGrid
  rw [Fintype.sum_option,zero_mass,Fintype.sum_sigma]
  simp only [code]
  simp_rw [level_mass]
  have hs := Fin.sum_univ_eq_sum_range (fun i : Nat => (2 : ℝ)^969*4^i/2^1074) 53
  rw [hs,← Finset.sum_div,← Finset.mul_sum]
  have h4 := sum_four_real 53
  have hbig : (4 : ℝ)^53 = 2^106 := by norm_num
  rw [hbig] at h4
  have hp : (2 : ℝ)^969*2^106 = 2^1075 := by rw [← pow_add]
  have hd : (2 : ℝ)^1075 = 2*2^1074 := by rw [pow_succ]; ring
  have h105 : (2 : ℝ)^1074 = 2^969*2^105 := by rw [← pow_add]
  rw [inv_pow,inv_pow]
  simp only [← one_div]
  field_simp
  nlinarith [h4,hp,hd,h105]

theorem le_grid (site : Site) :
    (program.law (code site)).toReal ≤ (IEEEGrid53.program.law (code site)).toReal := by
  rw [grid_mass,inv_pow]
  have hratio : (2 : ℝ)^1021/2^1074 = (2^53 : ℝ)⁻¹ := by
    rw [show (2 : ℝ)^1074 = 2^1021*2^53 by rw [← pow_add]]
    field_simp
  rw [← hratio]
  cases site with
  | none =>
    rw [mass _ (by decide)]
    simp only [code,Nat.zero_div,Nat.zero_sub,pow_zero]
    exact div_le_div_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ)^1021) (by positivity)
  | some pair =>
    rw [code,point_mass]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    have hl := pair.1.isLt
    omega

theorem event_onGrid : FiniteVariation.event program.law reachable = onGrid := by
  classical
  have hs : (Finset.univ : Finset Code).filter (fun c => c ∈ reachable) =
      (Finset.univ : Finset Site).image code := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,true_and,
      reachable,Set.mem_range]
  unfold FiniteVariation.event
  have hsum : (∑ c : Code, reachable.indicator (FiniteVariation.atom program.law) c) =
      ∑ c ∈ (Finset.univ : Finset Code).filter (fun c => c ∈ reachable),
        FiniteVariation.atom program.law c := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : c ∈ reachable
    · simp only [Set.indicator_of_mem h,h,↓reduceIte]
    · simp only [Set.indicator_of_notMem h,h,↓reduceIte]
  rw [hsum,hs,Finset.sum_image (fun _ _ _ _ h => code_injective h)]
  rfl

def discrepancy : ℚ := 1/3+1/(3*2^105)-1/2^1074

theorem distance_exact : FiniteVariation.distance IEEEGrid53.program.law program.law =
    (discrepancy : ℝ) := by
  rw [FiniteVariation.support_distance IEEEGrid53.program.law program.law reachable
    (fun c h => by rw [FiniteVariation.atom,outside_mass c h,ENNReal.toReal_zero])
    (by intro c h; obtain ⟨site,rfl⟩ := h; exact le_grid site),event_onGrid,onGrid_exact]
  simp only [discrepancy,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul,← one_div]
  ring

theorem exact_comparison :
    ExactTotalVariation IEEEGrid53.program.law program.law (discrepancy : ℝ) := by
  rw [← distance_exact]
  exact FiniteVariation.exact _ _

end Stochastic.IEEEGrid53.RoundDown
