-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.IEEEGrid53Word
@[expose] public section
namespace Stochastic.GumbelMidpoint
open scoped ENNReal

abbrev Code := Fin (2^32)

/-- The open 32-bit midpoint grid is encoded directly as binary64 bits.
No floating-point addition or conversion is used to form the midpoint. -/
def gridTicket (code : Code) : Fin (2^53) :=
  ⟨(2*code.val+1)*2^20,by have h := code.isLt; norm_num at h ⊢; omega⟩

def point (code : Code) : Float :=
  Numeric.IEEEUnit.native (IEEEGrid53.code (IEEEGrid53.ticketEquiv (gridTicket code)))

theorem point_value (code : Code) :
    Numeric.IEEE.observed (point code)=((2*code.val+1 : Nat) : ℚ)/2^33 := by
  rw [point,IEEEGrid53.native_point_value]
  change (((2*code.val+1)*2^20 : Nat) : ℚ)/2^53=((2*code.val+1 : Nat) : ℚ)/2^33
  norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem point_real (code : Code) :
    Numeric.IEEE.real (point code)=((2*code.val+1 : Nat) : ℝ)/2^33 := by
  rw [← Numeric.IEEE.observed_cast,point_value]
  push_cast
  rfl

theorem point_finite (code : Code) : (point code).isFinite=true :=
  Numeric.IEEEUnit.finite _

theorem point_lower (code : Code) : (1 : ℝ)/2^33≤Numeric.IEEE.real (point code) := by
  rw [point_real]
  have h : (1 : ℝ)≤((2*code.val+1 : Nat) : ℝ) := by exact_mod_cast (show 1≤2*code.val+1 by omega)
  exact div_le_div_of_nonneg_right h (by positivity)

theorem point_upper (code : Code) : Numeric.IEEE.real (point code)≤1-(1 : ℝ)/2^33 := by
  rw [point_real]
  have h : ((2*code.val+1 : Nat) : ℝ)≤2^33-1 := by
    have bound := code.isLt
    norm_num at bound
    have natural : 2*code.val+1≤8589934591 := by omega
    norm_num only [show (2 : ℝ)^33-1=8589934591 from by norm_num]
    exact_mod_cast natural
  have divided := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ)≤2^33)
  norm_num at divided ⊢
  exact divided

def select : Fin 32 ↪ Fin (1*64) where
  toFun i := ⟨i.val+32,by have h := i.isLt; omega⟩
  inj' := by
    intro i j same
    apply Fin.ext
    have h := congrArg Fin.val same
    dsimp only at h
    omega

def wordCode (source : EntropyVector.Words 1) : Code :=
  (BitVec.ofFnLE (fun i => EntropyBits.vectorEquiv 1 source (select i))).toFin

theorem word_law : (EntropyVector.seedProgram 1).law.map wordCode=
    (Program.uniform (2^32) (Nat.two_pow_pos 32)).law := by
  have h := congrArg (fun law : PMF (Fin 32 → Bool) => law.map
    (fun bits => (BitVec.ofFnLE bits).toFin)) (EntropyBits.selected_law select)
  simp only [PMF.map_comp,Function.comp_def] at h
  change (EntropyVector.seedProgram 1).law.map wordCode=_ at h
  rw [h]
  let encoding : (Fin 32 → Bool) ≃ Code :=
    (EntropyBits.bitEquiv 32).symm.trans BitVec.equivFin.toEquiv
  change (EntropyBits.bitProgram 32).law.map encoding=_
  ext value
  rw [PairwiseGenerator.map_equiv_apply,EntropyBits.bit_mass,Program.law_uniform,
    uniformLaw_apply,Nat.cast_pow,ENNReal.inv_pow]
  simp only [Nat.cast_ofNat]

end Stochastic.GumbelMidpoint
