-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEUniformEntropy
public import Stochastic.Sampling.IEEERoundingCells
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! The exact binary64 encoding of the uniform 53-bit grid. A ticket is
converted to its binade and significand using integer arithmetic; the native
output uses `Float.ofBits`. Adjacent IEEE rounding-cell widths are proved
without enumerating either the grid or all binary64 values. -/


namespace Stochastic.IEEEGrid53

open Numeric.IEEEUnit
open scoped BigOperators

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

abbrev Site := Option (Σ level : Fin 53, Fin (2^level.val))

theorem sum_two_powers (n : Nat) : (∑ i ∈ Finset.range n, 2^i)+1 = 2^n := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,pow_zero,zero_add]
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

theorem site_card : Fintype.card Site = 2^53 := by
  rw [Fintype.card_option,Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  exact sum_two_powers 53

def stepSize (level : Fin 53) : Nat := 2^(52-level.val)

theorem fraction_lt (level : Fin 53) (fraction : Fin (2^level.val)) :
    fraction.val*stepSize level < significands := by
  have h := Nat.mul_lt_mul_of_pos_right fraction.isLt (Nat.two_pow_pos (52-level.val))
  have he : 2^level.val*2^(52-level.val) = (2 : Nat)^52 := by
    rw [← pow_add]
    congr 1
    omega
  simpa only [stepSize,he,significands] using h

def pointCode (level : Fin 53) (fraction : Fin (2^level.val)) : Code :=
  ⟨(970+level.val)*significands+fraction.val*stepSize level,by
    have hf := fraction_lt level fraction
    have hl := level.isLt
    have hq : 970+level.val ≤ 1022 := by omega
    have hS : 0 < significands := by decide
    change (970+level.val)*significands+fraction.val*stepSize level < 1023*significands+1
    nlinarith⟩

def code : Site → Code
  | none => ⟨0,by decide⟩
  | some ⟨level,fraction⟩ => pointCode level fraction

theorem point_high (level : Fin 53) (fraction : Fin (2^level.val)) :
    (pointCode level fraction).val/significands = 970+level.val := by
  have hf := fraction_lt level fraction
  change ((970+level.val)*significands+fraction.val*stepSize level)/significands = _
  norm_num only [significands,pow_succ] at hf ⊢
  omega

theorem point_low (level : Fin 53) (fraction : Fin (2^level.val)) :
    (pointCode level fraction).val%significands = fraction.val*stepSize level := by
  have hf := fraction_lt level fraction
  change ((970+level.val)*significands+fraction.val*stepSize level)%significands = _
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod,
    Nat.zero_add,Nat.mod_eq_of_lt hf,Nat.mod_mod]

theorem point_ticks (level : Fin 53) (fraction : Fin (2^level.val)) :
    ticks (pointCode level fraction).val = (2^level.val+fraction.val)*2^1021 := by
  have hq : 970+level.val ≠ 0 := by omega
  have he : 970+level.val-1 = 969+level.val := by omega
  have hS : significands = 2^level.val*stepSize level := by
    rw [significands,stepSize,← pow_add]
    congr 1
    omega
  simp only [ticks,point_high,point_low,hq,↓reduceIte,he]
  rw [hS,← Nat.add_mul,Nat.mul_assoc,stepSize,← pow_add]
  congr 2
  omega

theorem point_value (level : Fin 53) (fraction : Fin (2^level.val)) :
    value (pointCode level fraction) = ((2^level.val+fraction.val : Nat) : ℚ)/2^53 := by
  rw [value,point_ticks,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hd : (2 : ℚ)^1074 = 2^1021*2^53 := by rw [← pow_add]
  rw [hd]
  field_simp

theorem point_injective : Function.Injective (fun value : (Σ level : Fin 53, Fin (2^level.val)) =>
    pointCode value.1 value.2) := by
  intro a b h
  have hhigh := congrArg (fun c : Code => c.val/significands) h
  rw [point_high,point_high] at hhigh
  have hlevel : a.1 = b.1 := Fin.ext (by omega)
  cases a with
  | mk level fraction =>
    cases b with
    | mk other second =>
      dsimp only at hlevel
      subst other
      have hlow := congrArg (fun c : Code => c.val%significands) h
      rw [point_low,point_low] at hlow
      have hfrac : fraction = second := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hlow)
      subst second
      rfl

theorem code_injective : Function.Injective code := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some pair =>
      have hv := congrArg (fun c : Code => c.val/significands) h
      simp only [code,Fin.val_mk,Nat.zero_div,point_high] at hv
      omega
  | some pair =>
    cases b with
    | none =>
      have hv := congrArg (fun c : Code => c.val/significands) h
      simp only [code,Fin.val_mk,Nat.zero_div,point_high] at hv
      omega
    | some other => exact congrArg Option.some (point_injective h)

def ticket : Site → Fin (2^53)
  | none => 0
  | some ⟨level,fraction⟩ => ⟨2^level.val+fraction.val,by
      have hf := fraction.isLt
      have hp := Nat.two_pow_pos level.val
      have hupper : 2^level.val+fraction.val < (2 : Nat)^(level.val+1) := by
        rw [pow_succ]
        omega
      exact hupper.trans_le (pow_le_pow_right₀ (by decide : 1 ≤ (2 : Nat)) (by omega))⟩

theorem log_level (level : Fin 53) (fraction : Fin (2^level.val)) :
    (2^level.val+fraction.val).log2 = level.val := by
  rw [Nat.log2_eq_log_two]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]
    omega

def site (value : Fin (2^53)) : Site :=
  if hzero : value.val = 0 then none else
    some ⟨⟨value.val.log2,by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_lt_of_lt_pow hzero value.isLt⟩,
      ⟨value.val-2^value.val.log2,by
        have hle : 2^value.val.log2 ≤ value.val := by
          rw [Nat.log2_eq_log_two]
          exact Nat.pow_log_le_self 2 hzero
        have hlt : value.val < 2^(value.val.log2+1) := by
          rw [Nat.log2_eq_log_two]
          exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) value.val
        have hlt' : value.val < 2^value.val.log2*2 :=
          hlt.trans_eq (pow_succ (2 : Nat) value.val.log2)
        change value.val-2^value.val.log2 < 2^value.val.log2
        omega⟩⟩

def ticketEquiv : Fin (2^53) ≃ Site where
  toFun := site
  invFun := ticket
  left_inv value := by
    apply Fin.ext
    by_cases hz : value.val = 0
    · simp only [site,hz,↓reduceDIte,ticket,Fin.val_zero]
    · have hp : 2^value.val.log2 ≤ value.val := by
        rw [Nat.log2_eq_log_two]
        exact Nat.pow_log_le_self 2 hz
      simp only [site,hz,↓reduceDIte,ticket,Fin.val_mk]
      omega
  right_inv value := by
    cases value with
    | none => simp only [ticket,site,Fin.val_zero,↓reduceDIte]
    | some pair =>
      rcases pair with ⟨level,fraction⟩
      have hp : 2^level.val+fraction.val ≠ 0 := by
        have h := Nat.two_pow_pos level.val
        omega
      simp only [ticket,site,Fin.val_mk,hp,↓reduceDIte]
      apply congrArg some
      apply Sigma.ext
      · apply Fin.ext
        exact log_level level fraction
      · apply (Fin.heq_ext_iff (congrArg (fun n => 2^n) (log_level level fraction))).mpr
        change 2^level.val+fraction.val-2^(2^level.val+fraction.val).log2 = fraction.val
        rw [log_level]
        omega

def program : Program Code :=
  (Program.uniform (2^53) (Nat.two_pow_pos 53)).map (fun value => code (ticketEquiv value))

def floatProgram : Program Float := program.map native

theorem native_point_value (value : Fin (2^53)) :
    Numeric.IEEE.observed (native (code (ticketEquiv value))) = (value.val : ℚ)/2^53 := by
  rw [Numeric.IEEEUnit.observed]
  have hticket : ticket (ticketEquiv value) = value := ticketEquiv.left_inv value
  cases hs : ticketEquiv value with
  | none =>
    simp only [hs,ticket,Fin.ext_iff,Fin.val_zero] at hticket
    rw [← hticket]
    simp only [code,Numeric.IEEEUnit.value,Fin.val_mk,ticks_zero,Nat.cast_zero,zero_div]
  | some pair =>
    rcases pair with ⟨level,fraction⟩
    simp only [hs,ticket,Fin.ext_iff] at hticket
    rw [← hticket]
    exact point_value level fraction

theorem point_predecessor_high (level : Fin 53) (fraction : Fin (2^level.val)) :
    ((pointCode level fraction).val-1)/significands =
      if fraction.val = 0 then 969+level.val else 970+level.val := by
  have hf := fraction_lt level fraction
  change ((970+level.val)*significands+fraction.val*stepSize level-1)/significands = _
  by_cases hz : fraction.val = 0
  · simp only [hz,zero_mul,add_zero,↓reduceIte]
    norm_num only [significands,pow_succ]
    omega
  · have hp : 0 < fraction.val*stepSize level :=
      Nat.mul_pos (Nat.pos_of_ne_zero hz) (Nat.two_pow_pos _)
    simp only [hz,↓reduceIte]
    norm_num only [significands,pow_succ] at hf ⊢
    omega

theorem point_interior (level : Fin 53) (fraction : Fin (2^level.val)) :
    0 < (pointCode level fraction).val ∧ (pointCode level fraction).val < oneCode := by
  have hf := fraction_lt level fraction
  have hS : 0 < significands := by decide
  have hq : 970+level.val ≤ 1022 := by omega
  change 0 < (970+level.val)*significands+fraction.val*stepSize level ∧
    (970+level.val)*significands+fraction.val*stepSize level < 1023*significands
  constructor <;> nlinarith

theorem nearest_width (c : Code) (hzero : 0 < c.val) (hupper : c.val < oneCode) :
    IEEEUniform.nearestCut (c.val+1)-IEEEUniform.nearestCut c.val =
      2^(c.val/significands-1)+2^((c.val-1)/significands-1) := by
  have hnext0 : c.val+1 ≠ 0 := by omega
  have hc0 : c.val ≠ 0 := by omega
  have hnext : c.val+1 ≤ oneCode := by omega
  have hc : c.val ≤ oneCode := by omega
  simp only [IEEEUniform.nearestCut,hnext0,hc0,hnext,hc,↓reduceIte,
    Nat.add_sub_cancel_right,ticks_succ]
  have he : c.val-1+1 = c.val := by omega
  have ht := ticks_succ (c.val-1)
  rw [he] at ht
  have hp := Nat.two_pow_pos (c.val/significands-1)
  have hp' := Nat.two_pow_pos ((c.val-1)/significands-1)
  omega

theorem point_nearest_width (level : Fin 53) (fraction : Fin (2^level.val)) :
    IEEEUniform.nearestCut ((pointCode level fraction).val+1)-
      IEEEUniform.nearestCut (pointCode level fraction).val =
      if fraction.val = 0 then 3*2^(968+level.val) else 2^(970+level.val) := by
  rw [nearest_width _ (point_interior level fraction).1 (point_interior level fraction).2,
    point_high,point_predecessor_high]
  by_cases hz : fraction.val = 0
  · simp only [hz,↓reduceIte]
    have he : 970+level.val-1 = 968+level.val+1 := by omega
    have hp : 969+level.val-1 = 968+level.val := by omega
    rw [he,hp,pow_succ]
    omega
  · simp only [hz,↓reduceIte]
    have he : 970+level.val = (970+level.val-1)+1 := by omega
    conv_rhs => rw [he,pow_succ]
    omega

end Stochastic.IEEEGrid53
