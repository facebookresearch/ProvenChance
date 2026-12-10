-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEPrefixProgram
public import Stochastic.Sampling.DyadicMass
public import Stochastic.Sampling.BitEntropy

@[expose] public section

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

/-! Exact binary64 cell masses and entropy-optimal prefix sampling.
Round-down has one dyadic leaf per stored output. Its expected fair-bit cost
is proved equal to Shannon entropy, and every bounded fair-bit sampler with
the same full output law has at least that expected cost.
-/

namespace Stochastic.IEEEUniform

open Numeric.IEEEUnit EntropyBits MeasureTheory
open scoped BigOperators ENNReal

abbrev DownCode := Fin oneCode

def queryCost (code : DownCode) : Nat := 1074-(code.val/significands-1)

theorem down_exponent (code : DownCode) : code.val/significands ≤ 1022 := by
  have h := code.isLt
  change code.val < 4607182418800017408 at h
  change code.val/4503599627370496 ≤ 1022
  omega

theorem query_exponents (code : DownCode) : code.val/significands-1+queryCost code = 1074 := by
  have h := down_exponent code
  unfold queryCost
  omega

def codeProgram : Program DownCode :=
  (Program.uniform (2^1074) (Nat.two_pow_pos 1074)).map downPartition.native

def encoding (code : DownCode) : Float := native (code.castLE (Nat.le_succ oneCode))

def floatProgram : Program Float := codeProgram.map encoding

theorem native_injective : Function.Injective Numeric.IEEEUnit.native := by
  intro a b h
  have hv := congrArg Numeric.IEEE.observed h
  rw [Numeric.IEEEUnit.observed,Numeric.IEEEUnit.observed] at hv
  exact value_strictMono.injective hv

theorem encoding_injective : Function.Injective encoding :=
  native_injective.comp (Fin.castLE_injective (Nat.le_succ oneCode))

private theorem mapped_mass {α β : Type*} (law : PMF α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (law.map f) (f a) = law a := by
  classical
  rw [PMF.map_apply,tsum_eq_single a]
  · exact ite_eq_left rfl
  · intro b hb
    apply ite_eq_right
    exact fun h => hb (hf h).symm

theorem code_mass (code : DownCode) :
    (codeProgram.law code).toReal = ((2 : ℝ)⁻¹)^queryCost code := by
  have h := downPartition.native_mass code
  dsimp only [downPartition] at h
  have hcell : (codeProgram.law code).toReal =
      (((ticks (code.val+1)-ticks code.val : Nat) : ENNReal)/(2^1074 : Nat)).toReal := by
    unfold codeProgram
    dsimp only [downPartition]
    rw [Program.law_map,Program.law_uniform]
    exact congrArg ENNReal.toReal h
  rw [hcell,ticks_succ,Nat.add_sub_cancel_left]
  simp only [ENNReal.toReal_div,Nat.cast_pow,Nat.cast_ofNat,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  have hpower := query_exponents code
  rw [← hpower,pow_add,div_mul_eq_div_div,div_self (by positivity),one_div,inv_pow]

theorem float_mass (code : DownCode) :
    (floatProgram.law (encoding code)).toReal = ((2 : ℝ)⁻¹)^queryCost code := by
  rw [floatProgram,Program.law_map,mapped_mass _ _ encoding_injective,code_mass]

theorem float_information (code : DownCode) :
    BitProgram.information floatProgram.law (encoding code) = (queryCost code : ℝ) := by
  unfold BitProgram.information
  rw [float_mass,Real.log_pow,Real.log_inv]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp

theorem floatProgram_law : floatProgram.law.toMeasure =
    Probability.uniformUnit.measure.map roundDown := by
  have h := congrArg (fun law : PMF (Fin (2^1074)) =>
    law.map (fun ticket => native (downCode ticket))) (ticket_law (n := 17) 1074 (by decide))
  simp only [PMF.map_comp,Function.comp_def] at h
  have hleft : (EntropyVector.seedProgram 17).law.map down =
      (EntropyVector.seedProgram 17).law.map (fun source => native (downCode (ticket 1074 (by decide) source))) := rfl
  have hright : floatProgram.law =
      (Program.uniform (2^1074) (Nat.two_pow_pos 1074)).law.map (fun ticket => native (downCode ticket)) := by
    unfold floatProgram codeProgram
    dsimp only [downPartition]
    rw [Program.law_map,Program.law_map,PMF.map_comp]
    rfl
  rw [hright,← h,← hleft]
  exact down_law

theorem prefixProgram_law : (BitProgram.program IEEEPrefixProgram.uniform).law = floatProgram.law := by
  apply PMF.toMeasure_injective
  rw [IEEEPrefixProgram.law,floatProgram_law]

theorem prefix_code_cost (bits : Fin 1074 → Bool) :
    queryCost (IEEEPrefixUniform.code bits) = (IEEEPrefixUniform.sample 1022 bits).used := by
  let draw := IEEEPrefixUniform.sample 1022 bits
  have hc := IEEEPrefixUniform.cost_exponent 1022 bits
  have he := IEEEPrefixUniform.exponent_bound 1022 bits
  change draw.exponent ≤ 1022 at he
  change if draw.exponent = 0 then draw.used = 52+1022
    else draw.used+draw.exponent = 53+1022 at hc
  unfold queryCost IEEEPrefixUniform.code
  change 1074-((draw.exponent*significands+draw.fraction.val)/significands-1) = draw.used
  rw [fields_code_div _ _ draw.fraction.isLt]
  split at hc <;> rename_i hz <;> omega

theorem prefix_run (bits : Fin 1074 → Bool) :
    BitProgram.run IEEEPrefixProgram.uniform bits =
      (encoding (IEEEPrefixUniform.code bits),(IEEEPrefixUniform.sample 1022 bits).used) := by
  unfold IEEEPrefixProgram.uniform
  rw [BitProgram.run_map,IEEEPrefixProgram.run_sampler]
  apply Prod.ext
  · unfold IEEEPrefixProgram.output encoding Numeric.IEEEUnit.native IEEEPrefixUniform.code
    let draw := IEEEPrefixUniform.sample 1022 bits
    change nativeFields draw.exponent draw.fraction.val =
      nativeFields ((draw.exponent*significands+draw.fraction.val)/significands)
        ((draw.exponent*significands+draw.fraction.val)%significands)
    rw [fields_code_div _ _ draw.fraction.isLt,fields_code_mod _ _ draw.fraction.isLt]
  · rfl

theorem prefix_information (bits : Fin 1074 → Bool) :
    BitProgram.information (BitProgram.program IEEEPrefixProgram.uniform).law
      (BitProgram.run IEEEPrefixProgram.uniform bits).1 =
      ((BitProgram.run IEEEPrefixProgram.uniform bits).2 : ℝ) := by
  rw [prefixProgram_law,prefix_run,float_information,prefix_code_cost]

/-- Expected query cost for the written program, including every subnormal
output and the all-zero prefix. A word buffer amortizes its prefetched bits. -/
theorem prefix_expected_queries :
    (BitProgram.evaluation IEEEPrefixProgram.uniform).expect (fun result => (result.2 : ℝ)) =
      54-2/(2^1022 : ℝ) := by
  rw [BitProgram.expect_of_map_law (Program.iid 1074 Program.coin) (BitProgram.run IEEEPrefixProgram.uniform)
    (BitProgram.evaluation IEEEPrefixProgram.uniform) (BitProgram.law _) (fun result => (result.2 : ℝ))]
  simp only [Function.comp_def,prefix_run]
  change (Program.iid (52+1022) Program.coin).expect
    (fun bits => ((IEEEPrefixUniform.sample 1022 bits).used : ℝ)) = 54-2/(2^1022 : ℝ)
  exact IEEEPrefixUniform.expected_cost 1022

theorem prefix_entropy : BitProgram.entropy floatProgram.law = 54-2/(2^1022 : ℝ) := by
  rw [← prefixProgram_law,BitProgram.entropy_program]
  rw [BitProgram.expect_of_map_law (Program.iid 1074 Program.coin)
    (fun bits => (BitProgram.run IEEEPrefixProgram.uniform bits).1)
    (BitProgram.program IEEEPrefixProgram.uniform) (BitProgram.value_law _)
    (BitProgram.information (BitProgram.program IEEEPrefixProgram.uniform).law)]
  simp only [Function.comp_def]
  simp_rw [prefix_information]
  simp only [prefix_run]
  change (Program.iid (52+1022) Program.coin).expect
    (fun bits => ((IEEEPrefixUniform.sample 1022 bits).used : ℝ)) = 54-2/(2^1022 : ℝ)
  exact IEEEPrefixUniform.expected_cost 1022

/-- No bounded fair-bit algorithm with the same complete Float law can
improve the prefix procedure's expected query cost. -/
theorem prefix_optimal {n : Nat} (other : BitProgram Float n)
    (hlaw : (BitProgram.program other).law = floatProgram.law) :
    54-2/(2^1022 : ℝ) ≤ (BitProgram.evaluation other).expect (fun result => (result.2 : ℝ)) := by
  have h := BitProgram.entropy_le_queries other
  rw [hlaw,prefix_entropy] at h
  exact h

end Stochastic.IEEEUniform
