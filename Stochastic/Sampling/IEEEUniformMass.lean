-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEGrid53Mass
public import Stochastic.Sampling.IEEEPrefixProgram
public import Stochastic.Sampling.BitEntropy

@[expose] public section

namespace Stochastic.IEEEUniform

open Numeric.IEEEUnit
open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

def castCell : Fin downPartition.cells → Fin oneCode := Fin.cast (by rfl)

theorem castCell_injective : Function.Injective castCell := by
  intro a b h
  exact Fin.ext (congrArg (fun c : Fin oneCode => c.val) h)

def downCodeProgram : Program (Fin oneCode) :=
  ((Program.uniform downPartition.total downPartition.total_positive).map downPartition.native).map castCell

def downFloatProgram : Program Float :=
  downCodeProgram.map (fun c => native (c.castLE (Nat.le_succ oneCode)))

theorem down_code_mass (c : Fin oneCode) :
    downCodeProgram.law c = (2 : ENNReal)^(c.val/significands-1)/2^1074 := by
  let cell : Fin downPartition.cells := Fin.cast (by rfl) c
  have he : castCell cell = c := by apply Fin.ext; rfl
  have h := IEEEGrid53.mapped_mass
    ((uniformLaw downPartition.total downPartition.total_positive).map downPartition.native)
    castCell castCell_injective cell
  rw [he] at h
  rw [downCodeProgram,Program.law_map,Program.law_map,Program.law_uniform,h,downPartition.native_mass]
  change ((ticks (c.val+1)-ticks c.val : Nat) : ENNReal)/(2^1074 : Nat) = _
  rw [ticks_succ,Nat.add_sub_cancel_left,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_ofNat]

theorem cast_native_injective : Function.Injective
    (fun c : Fin oneCode => native (c.castLE (Nat.le_succ oneCode))) := by
  intro a b h
  have hc := IEEEUniform.native_injective h
  exact Fin.ext (congrArg (fun c : Code => c.val) hc)

theorem down_float_mass (c : Fin oneCode) :
    downFloatProgram.law (native (c.castLE (Nat.le_succ oneCode))) =
      (2 : ENNReal)^(c.val/significands-1)/2^1074 := by
  rw [downFloatProgram,Program.law_map,
    IEEEGrid53.mapped_mass downCodeProgram.law _ cast_native_injective c,down_code_mass]

theorem downFloat_reference : downFloatProgram.law =
    (EntropyVector.seedProgram 17).law.map down := by
  have h := congrArg (fun law : PMF (Fin (2^1074)) => law.map
    (fun ticket => native (downCode ticket)))
    (EntropyBits.ticket_law (n := 17) 1074 (by decide))
  simp only [PMF.map_comp,Function.comp_def] at h
  have hd : (fun source : EntropyVector.Words 17 =>
      native (downCode (EntropyBits.ticket 1074 (by decide) source))) = down := by
    funext source
    rfl
  rw [hd,Program.law_uniform] at h
  unfold downFloatProgram downCodeProgram
  rw [Program.law_map,Program.law_map,Program.law_map,Program.law_uniform,PMF.map_comp,PMF.map_comp]
  change (uniformLaw (2^1074) (Nat.two_pow_pos 1074)).map
    (fun ticket => native ((castCell (downPartition.native ticket)).castLE (Nat.le_succ oneCode))) =
      (EntropyVector.seedProgram 17).law.map down
  calc
    _ = (uniformLaw (2^1074) (Nat.two_pow_pos 1074)).map
        (fun ticket => native (downCode ticket)) := by
      rfl
    _ = _ := h.symm

theorem prefix_program_law : (BitProgram.program IEEEPrefixProgram.uniform).law = downFloatProgram.law := by
  apply PMF.toMeasure_injective
  rw [downFloat_reference,down_law]
  exact IEEEPrefixProgram.law

theorem power_div (a b : Nat) :
    (2 : ENNReal)^a/2^(a+b) = (2⁻¹ : ENNReal)^b := by
  have hn : (2 : ENNReal)^a ≠ 0 := by positivity
  have ht : (2 : ENNReal)^a ≠ ∞ := by finiteness
  rw [pow_add,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hn) (Or.inl ht),
    ← mul_assoc,ENNReal.mul_inv_cancel hn ht,one_mul,ENNReal.inv_pow]

theorem prefix_self_mass (source : EntropyVector.Words 17) :
    (BitProgram.program IEEEPrefixProgram.uniform).law (IEEEPrefixUniform.native source) =
      (2⁻¹ : ENNReal)^(IEEEPrefixUniform.bitCost source) := by
  let bits := EntropyBits.takeBits 1074 (by decide : 1074 ≤ 17*64) source
  let draw := IEEEPrefixUniform.sample 1022 bits
  have hcost := IEEEPrefixUniform.cost_exponent 1022 bits
  change (if draw.exponent = 0 then draw.used = 1074 else draw.used+draw.exponent = 1075) at hcost
  have hsum : (draw.exponent-1)+draw.used = 1074 := by
    by_cases he : draw.exponent = 0
    · rw [ite_eq_left he] at hcost
      omega
    · rw [ite_eq_right he] at hcost
      omega
  have hhigh : (IEEEPrefixUniform.code bits).val/significands = draw.exponent := by
    change (draw.exponent*significands+draw.fraction.val)/significands = draw.exponent
    exact fields_code_div _ _ draw.fraction.isLt
  have hp : (2 : ENNReal)^1074 = 2^((draw.exponent-1)+draw.used) := congrArg (fun n => (2 : ENNReal)^n) hsum.symm
  rw [prefix_program_law]
  change downFloatProgram.law (native ((IEEEPrefixUniform.code bits).castLE (Nat.le_succ oneCode))) =
    (2⁻¹ : ENNReal)^draw.used
  rw [down_float_mass,hhigh,hp,power_div]

end Stochastic.IEEEUniform
