-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEGrid53

@[expose] public section

/-! The exact mass of every reachable 53-bit-grid point under the correctly
rounded binary64 uniform law. The finite binade sums include the truncated
zero cell and the predecessor-binade correction at every power of two. -/


namespace Stochastic.IEEEGrid53

open Numeric.IEEEUnit
open scoped BigOperators ENNReal

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

theorem mapped_mass {α β : Type*} (law : PMF α) (f : α → β)
    (hf : Function.Injective f) (a : α) : (law.map f) (f a) = law a := by
  classical
  rw [PMF.map_apply,tsum_eq_single a]
  · exact ite_eq_left rfl
  · intro b hb
    apply ite_eq_right
    exact fun h => hb (hf h).symm

theorem grid_mass (value : Site) : (program.law (code value)).toReal = (2 : ℝ)⁻¹^53 := by
  have hf : Function.Injective (fun ticket => code (ticketEquiv ticket)) :=
    code_injective.comp ticketEquiv.injective
  have h := mapped_mass (Program.uniform (2^53) (Nat.two_pow_pos 53)).law
    (fun ticket => code (ticketEquiv ticket)) hf (ticketEquiv.symm value)
  rw [ticketEquiv.apply_symm_apply] at h
  rw [program,Program.law_map,h,Program.law_uniform,uniformLaw_apply,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat,inv_pow]

def nearestProgram : Program Code :=
  (Program.uniform (2^1075) (Nat.two_pow_pos 1075)).map IEEEUniform.nearestCode

theorem nearest_mass (c : Code) : (nearestProgram.law c).toReal =
    ((IEEEUniform.nearestCut (c.val+1)-IEEEUniform.nearestCut c.val : Nat) : ℝ)/2^1075 := by
  have h := IEEEUniform.nearestPartition.native_mass c
  change ((uniformLaw (2^1075) (Nat.two_pow_pos 1075)).map IEEEUniform.nearestCode) c =
    ((IEEEUniform.nearestCut (c.val+1)-IEEEUniform.nearestCut c.val : Nat) : ENNReal)/(2^1075 : Nat) at h
  rw [nearestProgram,Program.law_map,Program.law_uniform,h,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat]

theorem nearest_zero_mass : (nearestProgram.law (code none)).toReal = (2 : ℝ)⁻¹^1075 := by
  rw [nearest_mass]
  norm_num [code,IEEEUniform.nearestCut,ticks,significands,oneCode]

theorem nearest_point_mass (level : Fin 53) (fraction : Fin (2^level.val)) :
    (nearestProgram.law (pointCode level fraction)).toReal =
      if fraction.val = 0 then (3 : ℝ)*2^(968+level.val)/2^1075 else 2^(970+level.val)/2^1075 := by
  rw [nearest_mass,point_nearest_width]
  by_cases hz : fraction.val = 0 <;>
    simp only [hz,↓reduceIte,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem sum_first (n : Nat) (hn : 0 < n) (a b : ℝ) :
    (∑ i : Fin n, if i.val = 0 then a else b) = a+((n-1 : Nat) : ℝ)*b := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,↓reduceIte,Fin.val_succ,Nat.add_one_ne_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_sub_cancel_right]

theorem nearest_level_mass (level : Fin 53) :
    (∑ fraction : Fin (2^level.val), (nearestProgram.law (pointCode level fraction)).toReal) =
      ((2 : ℝ)^970*4^level.val-2^968*2^level.val)/2^1075 := by
  simp_rw [nearest_point_mass]
  rw [sum_first _ (Nat.two_pow_pos _)]
  have hc : ((2^level.val-1 : Nat) : ℝ) = (2 : ℝ)^level.val-1 := by
    rw [Nat.cast_sub (by have h := Nat.two_pow_pos level.val; omega),
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  have hp : (2 : ℝ)^970 = 4*2^968 := by
    change (2 : ℝ)^(968+2) = _
    rw [pow_add,show (2 : ℝ)^2 = 4 by norm_num,mul_comm]
  have h4 : (4 : ℝ)^level.val = ((2 : ℝ)^level.val)^2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,← pow_mul,Nat.mul_comm 2 level.val,pow_mul]
  rw [hc,pow_add,pow_add,hp,h4]
  ring

theorem sum_two_real (n : Nat) : (∑ i ∈ Finset.range n, (2 : ℝ)^i)+1 = 2^n := by
  exact_mod_cast sum_two_powers n

theorem sum_four_real (n : Nat) : 3*(∑ i ∈ Finset.range n, (4 : ℝ)^i)+1 = 4^n := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,pow_zero,mul_zero,zero_add]
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    nlinarith

noncomputable def nearestOnGrid : ℝ := ∑ value : Site, (nearestProgram.law (code value)).toReal

theorem nearestOnGrid_exact : nearestOnGrid =
    (2 : ℝ)/3-2⁻¹^54-(2⁻¹^107)/3+2⁻¹^1075 := by
  unfold nearestOnGrid
  rw [Fintype.sum_option,nearest_zero_mass,Fintype.sum_sigma]
  simp only [code]
  simp_rw [nearest_level_mass]
  have hs := Fin.sum_univ_eq_sum_range
    (fun value : Nat => ((2 : ℝ)^970*4^value-2^968*2^value)/2^1075) 53
  rw [hs]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h2 := sum_two_real 53
  have h4 := sum_four_real 53
  have hbig : (4 : ℝ)^53 = 2^106 := by norm_num
  rw [hbig] at h4
  have hp : (2 : ℝ)^970*2^106 = 2^1076 := by rw [← pow_add]
  have hp' : (2 : ℝ)^968*2^53 = 2^1021 := by rw [← pow_add]
  have hd : (2 : ℝ)^1076 = 2*2^1075 := by rw [pow_succ]; ring
  have hsmall : (2 : ℝ)^970 = 4*2^968 := by
    change (2 : ℝ)^(968+2) = _
    rw [pow_add,show (2 : ℝ)^2 = 4 by norm_num,mul_comm]
  have h54 : (2 : ℝ)^1075 = 2^1021*2^54 := by rw [← pow_add]
  have h107 : (2 : ℝ)^1075 = 2^968*2^107 := by rw [← pow_add]
  rw [inv_pow,inv_pow,inv_pow]
  simp only [← one_div]
  field_simp
  nlinarith [h2,h4,hp,hp',hd,hsmall,h54,h107]

end Stochastic.IEEEGrid53
