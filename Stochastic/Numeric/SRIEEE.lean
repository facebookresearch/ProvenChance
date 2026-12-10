-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEEUnitEncoding
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.StochasticRuntime
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Logarithm
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

set_option maxRecDepth 8192

/-! Exact binary64 stochastic rounding cells used by fixed-input recursive
summation. Rounding consumes an explicit integer entropy value and calls the
FloatLib policy runtime on the exact rational, without an intermediate nearest
rounding. Distribution assumptions are kept separate from this deterministic
refinement. -/

namespace Stochastic.Numeric.SRIEEE

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

def base : Nat := 2^52
def policy : QuantizationPolicy := {rounding := .stochastic}

def small (offset : Nat) : Model FloatFormat.binary64 :=
  Model.ofFields FloatFormat.binary64 false 1075 offset

def large (offset : Nat) : Model FloatFormat.binary64 :=
  Model.ofFields FloatFormat.binary64 false 1076 offset

theorem small_native_bits (offset : Nat) (ho : offset < base) :
    (Float.ofModel (Model.toFloatModel (small offset))).toBits = UInt64.ofNat (1075*base+offset) := by
  simpa only [IEEEUnit.nativeFields,IEEEUnit.fields,small,base,IEEEUnit.significands] using
    IEEEUnit.nativeFields_bits 1075 offset (by decide) ho

def round (entropy : Nat) (value : ℚ) : Model FloatFormat.binary64 :=
  Model.Policy.roundRatGeneralOfDenNeZero FloatFormat.binary64 policy entropy
    (decide (value.num < 0)) value.num.natAbs value.den value.den_nz

def add (entropy : Nat) (left right : Model FloatFormat.binary64) :
    Option (Model FloatFormat.binary64) := do
  let x ← Model.toRat? left
  let y ← Model.toRat? right
  return round entropy (x+y)

theorem pack_small (mantissa : Nat) (hhi : mantissa < 2*base)
    (overflow : Model FloatFormat.binary64) :
    Model.packRoundedNormal FloatFormat.binary64 false overflow 52 mantissa =
      small (mantissa-base) := by
  have hc : (mantissa == Model.pow2 (FloatFormat.binary64.fracWidth+1)) = false := by
    change (mantissa == 2*base) = false
    exact beq_eq_false_iff_ne.mpr (by omega)
  unfold Model.packRoundedNormal
  rw [hc]
  with_unfolding_all rfl

theorem pack_large (mantissa : Nat) (hhi : mantissa < 2*base)
    (overflow : Model FloatFormat.binary64) :
    Model.packRoundedNormal FloatFormat.binary64 false overflow 53 mantissa =
      large (mantissa-base) := by
  have hc : (mantissa == Model.pow2 (FloatFormat.binary64.fracWidth+1)) = false := by
    change (mantissa == 2*base) = false
    exact beq_eq_false_iff_ne.mpr (by omega)
  unfold Model.packRoundedNormal
  rw [hc]
  with_unfolding_all rfl

theorem half_log (t : Nat) (hlo : base ≤ t) (hhi : t+1 < 2*base) :
    RationalBinary.floorLog2 (2*t+1) 2 = 52 := by
  have hlor : (base : ℝ) ≤ t := by exact_mod_cast hlo
  have hhir : (t : ℝ)+1 < 2*base := by exact_mod_cast hhi
  apply Model.floorLog2_eq_of_bounds
  · norm_num [Model.bpow,FloatLib.Floats.Formats.Flocq.bpow_binaryRadix,base] at hlor ⊢
    have hreal : (4503599627370496 : ℝ) ≤ t := by exact_mod_cast hlor
    linarith
  · norm_num [Model.bpow,FloatLib.Floats.Formats.Flocq.bpow_binaryRadix,base] at hhir ⊢
    linarith

theorem integer_log (t : Nat) (hlo : base ≤ t) (hhi : t < 2*base) :
    RationalBinary.floorLog2 t 1 = 52 := by
  have hlor : (base : ℝ) ≤ t := by exact_mod_cast hlo
  have hhir : (t : ℝ) < 2*base := by exact_mod_cast hhi
  apply Model.floorLog2_eq_of_bounds
  · norm_num [Model.bpow,FloatLib.Floats.Formats.Flocq.bpow_binaryRadix,base] at hlor ⊢
    exact hlor
  · norm_num [Model.bpow,FloatLib.Floats.Formats.Flocq.bpow_binaryRadix,base] at hhir ⊢
    exact hhir

theorem large_log (t : Nat) (hlo : 2*base ≤ t) (hhi : t < 4*base) :
    RationalBinary.floorLog2 t 1 = 53 := by
  have hlor : (2*base : ℝ) ≤ t := by exact_mod_cast hlo
  have hhir : (t : ℝ) < 4*base := by exact_mod_cast hhi
  apply Model.floorLog2_eq_of_bounds
  · norm_num [Model.bpow,FloatLib.Floats.Formats.Flocq.bpow_binaryRadix,base] at hlor ⊢
    exact hlor
  · norm_num [Model.bpow,FloatLib.Floats.Formats.Flocq.bpow_binaryRadix,base] at hhir ⊢
    exact hhir

theorem half_cell (entropy t : Nat) (hlo : base ≤ t) (hhi : t+1 < 2*base) :
    Model.Policy.roundRatGeneralOfDenNeZero FloatFormat.binary64 policy entropy false
      (2*t+1) 2 (by decide) =
        small (t+(if entropy%2 = 0 then 1 else 0)-base) := by
  have hn : 2*t+1 ≠ 0 := by omega
  unfold Model.Policy.roundRatGeneralOfDenNeZero
  rw [half_log t hlo hhi]
  simp only [beq_iff_eq,hn,↓reduceIte]
  with_unfolding_all
    change Model.packRoundedNormal FloatFormat.binary64 false _ 52
      (Model.Policy.roundQuot .stochastic false entropy (2*t+1) 2) = _
  rw [Model.Policy.roundQuot_stochastic]
  have hd : (2*t+1)/2 = t := by omega
  have hm : (2*t+1)%2 = 1 := by omega
  rw [hd,hm]
  by_cases he : entropy%2 = 0
  · simp only [he,↓reduceIte]
    exact pack_small (t+1) hhi _
  · have hlt : ¬ entropy%2 < 1 := by omega
    simp only [he,hlt,↓reduceIte,Nat.add_zero]
    exact pack_small t (by omega) _

theorem integer_cell (entropy t : Nat) (hlo : base ≤ t) (hhi : t < 2*base) :
    Model.Policy.roundRatGeneralOfDenNeZero FloatFormat.binary64 policy entropy false
      t 1 (by decide) = small (t-base) := by
  have hn : t ≠ 0 := by
    have : 0 < base := by decide
    omega
  unfold Model.Policy.roundRatGeneralOfDenNeZero
  rw [integer_log t hlo hhi]
  simp only [beq_iff_eq,hn,↓reduceIte]
  with_unfolding_all
    change Model.packRoundedNormal FloatFormat.binary64 false _ 52
      (Model.Policy.roundQuot .stochastic false entropy t 1) = _
  rw [Model.Policy.roundQuot_stochastic]
  simp only [Nat.mod_one,Nat.div_one,lt_self_iff_false,↓reduceIte]
  exact pack_small t hhi _

theorem large_integer_cell (entropy t : Nat) (hlo : 2*base ≤ t) (hhi : t+2 < 4*base) :
    Model.Policy.roundRatGeneralOfDenNeZero FloatFormat.binary64 policy entropy false
      t 1 (by decide) =
        large (t/2+(if entropy%2 < t%2 then 1 else 0)-base) := by
  have hn : t ≠ 0 := by
    have : 0 < base := by decide
    omega
  unfold Model.Policy.roundRatGeneralOfDenNeZero
  rw [large_log t hlo (by omega)]
  simp only [beq_iff_eq,hn,↓reduceIte]
  with_unfolding_all
    change Model.packRoundedNormal FloatFormat.binary64 false _ 53
      (Model.Policy.roundQuot .stochastic false entropy t 2) = _
  rw [Model.Policy.roundQuot_stochastic]
  by_cases he : entropy%2 < t%2
  · simp only [he,↓reduceIte]
    exact pack_large (t/2+1) (by omega) _
  · simp only [he,↓reduceIte,Nat.add_zero]
    exact pack_large (t/2) (by omega) _

theorem fields_rat (exponent fraction : Nat) (he : 0 < exponent)
    (hemax : exponent < 2047) (hf : fraction < base) :
    Model.toRat? (Model.ofFields FloatFormat.binary64 false exponent fraction) =
      some (((base+fraction : Nat) : ℚ)*2^((exponent : Int)-1075)) := by
  have hfinite : Model.isFinite (Model.ofFields FloatFormat.binary64 false exponent fraction) = true := by
    rw [Model.isFinite_ofFields FloatFormat.binary64 false exponent fraction
      (by change exponent < 2048; omega) hf]
    change (exponent != 2047) = true
    exact bne_iff_ne.mpr (by omega)
  unfold Model.toRat?
  rw [Model.toDyadic?_ofFields_of_isFinite FloatFormat.binary64 false exponent fraction
    (by change exponent < 2048; omega) hf hfinite]
  simp only [show exponent ≠ 0 by omega,↓reduceIte,Option.map_some,Dyadic.toRat_mk_false]
  change some (((base+fraction : Nat) : ℚ)*2^((exponent : Int)-1023-52)) = _
  rw [show (exponent : Int)-1023-52 = (exponent : Int)-1075 by omega]

theorem small_rat (offset : Nat) (ho : offset < base) :
    Model.toRat? (small offset) = some ((base+offset : Nat) : ℚ) := by
  rw [small,fields_rat 1075 offset (by decide) (by decide) ho]
  norm_num

theorem large_rat (offset : Nat) (ho : offset < base) :
    Model.toRat? (large offset) = some (2*((base+offset : Nat) : ℚ)) := by
  rw [large,fields_rat 1076 offset (by decide) (by decide) ho]
  norm_num
  ring

def half : Model FloatFormat.binary64 := Model.ofFields FloatFormat.binary64 false 1022 0
def negativeBase : Model FloatFormat.binary64 := Model.ofFields FloatFormat.binary64 true 1075 0

theorem half_rat : Model.toRat? half = some (1/2 : ℚ) := by
  rw [half,fields_rat 1022 0 (by decide) (by decide) (by norm_num [base])]
  norm_num [base]

theorem base_rat : Model.toRat? (small 0) = some (base : ℚ) := by
  simpa only [Nat.add_zero] using small_rat 0 (by norm_num [base])

theorem negativeBase_rat : Model.toRat? negativeBase = some (-(base : ℚ)) := by
  have hf : (0 : Nat) < base := by norm_num [base]
  have hfinite : Model.isFinite negativeBase = true := by
    rw [negativeBase,Model.isFinite_ofFields FloatFormat.binary64 true 1075 0 (by decide) hf]
    decide
  unfold Model.toRat?
  rw [negativeBase,Model.toDyadic?_ofFields_of_isFinite FloatFormat.binary64 true 1075 0
    (by decide) hf hfinite]
  simp only [show (1075 : Nat) ≠ 0 by decide,↓reduceIte,Option.map_some]
  change some (-((base+0 : Nat) : ℚ)*2^((1075 : Int)-1023-52)) = _
  norm_num

theorem round_integer (entropy t : Nat) (hlo : base ≤ t) (hhi : t < 2*base) :
    round entropy (t : ℚ) = small (t-base) := by
  unfold round
  simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,Int.natCast_nonneg,
    not_lt_of_ge,decide_false]
  exact integer_cell entropy t hlo hhi

theorem round_large_integer (entropy t : Nat) (hlo : 2*base ≤ t) (hhi : t+2 < 4*base) :
    round entropy (t : ℚ) = large (t/2+(if entropy%2 < t%2 then 1 else 0)-base) := by
  unfold round
  simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,Int.natCast_nonneg,
    not_lt_of_ge,decide_false]
  exact large_integer_cell entropy t hlo hhi

theorem round_half (entropy t : Nat) (hlo : base ≤ t) (hhi : t+1 < 2*base) :
    round entropy ((t : ℚ)+1/2) = small (t+(if entropy%2 = 0 then 1 else 0)-base) := by
  let q : ℚ := (t : ℚ)+1/2
  have hd : q.den = 2 := by
    dsimp only [q]
    rw [Rat.natCast_add_den]
    with_unfolding_all decide
  have hn : q.num = (2*t+1 : Nat) := by
    have h := Rat.num_div_den q
    rw [hd] at h
    dsimp only [q] at h
    have he : (q.num : ℚ) = ((2*t+1 : Nat) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast he
  change round entropy q = _
  unfold round
  simp only [hn,hd,Int.natAbs_natCast,Int.natCast_nonneg,not_lt_of_ge,decide_false]
  exact half_cell entropy t hlo hhi

theorem add_half (entropy offset : Nat) (ho : offset+1 < base) :
    add entropy (small offset) half = some (small (offset+(if entropy%2 = 0 then 1 else 0))) := by
  unfold add
  rw [small_rat offset (by omega),half_rat]
  change some (round entropy (((base+offset : Nat) : ℚ)+1/2)) = _
  rw [round_half entropy (base+offset) (by omega) (by omega)]
  apply congrArg (fun n : Nat => some (small n))
  omega

theorem add_base (entropy offset : Nat) (ho : offset+2 < base) :
    add entropy (small offset) (small 0) =
      some (large (offset/2+(if entropy%2 < offset%2 then 1 else 0))) := by
  unfold add
  rw [small_rat offset (by omega),base_rat]
  change some (round entropy ((((base+offset : Nat) : ℚ)+(base : ℚ)))) = _
  have he : (((base+offset : Nat) : ℚ)+(base : ℚ)) = ((2*base+offset : Nat) : ℚ) := by
    push_cast
    ring
  rw [he,round_large_integer entropy (2*base+offset) (by omega) (by omega)]
  have hd : (2*base+offset)/2 = base+offset/2 := by omega
  have hm : (2*base+offset)%2 = offset%2 := by omega
  rw [hd,hm]
  apply congrArg (fun n : Nat => some (large n))
  omega

theorem subtract_base (entropy offset : Nat) (ho : 2*offset < base) :
    add entropy (large offset) negativeBase = some (small (2*offset)) := by
  unfold add
  rw [large_rat offset (by omega),negativeBase_rat]
  change some (round entropy (2*(((base+offset : Nat) : ℚ)) + -(base : ℚ))) = _
  have he : 2*(((base+offset : Nat) : ℚ)) + -(base : ℚ) = ((base+2*offset : Nat) : ℚ) := by
    push_cast
    ring
  rw [he,round_integer entropy (base+2*offset) (by omega) (by omega)]
  apply congrArg (fun n : Nat => some (small n))
  omega

end Stochastic.Numeric.SRIEEE
