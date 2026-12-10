-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEEPositive.Rounding
@[expose] public section
set_option exponentiation.threshold 4096
namespace Stochastic.Numeric.IEEESigned
open FloatLib.Floats.Formats.BinaryInterchange

def half : Nat := IEEEPositive.lastCode+1
def cells : Nat := 2*half
abbrev Code := Fin cells

theorem half_positive : 0 < half := Nat.zero_lt_succ _
theorem cells_positive : 0 < cells := by unfold cells; exact Nat.mul_pos (by decide) half_positive
theorem enough_search : cells-1 < 2^64 := by with_unfolding_all decide

def magnitude (i : Code) : IEEEPositive.Code :=
  ⟨if i.val < half then half-1-i.val else i.val-half,by
    have hi := i.isLt
    change i.val < 2*half at hi
    change (if i.val < half then half-1-i.val else i.val-half) < half
    split_ifs <;> omega⟩

def positiveValue (i : Nat) : ℚ := (IEEEPositive.ticks i : ℚ)/2^1074

/-- The two zero encodings remain distinct positions in the ordered list. -/
def value (i : Nat) : ℚ :=
  if i < half then -positiveValue (half-1-i) else positiveValue (i-half)

def native (i : Code) : Float :=
  let code := magnitude i
  if i.val < half then
    Float.ofModel (Model.toFloatModel
      (Model.neg (IEEEPositive.fields (code.val/IEEEPositive.significands)
        (code.val%IEEEPositive.significands))))
  else IEEEPositive.native code

theorem positiveValue_strictMono : StrictMono positiveValue := by
  intro i j hij
  unfold positiveValue
  apply div_lt_div_of_pos_right
  · exact_mod_cast IEEEUnit.ticks_strictMono hij
  · positivity

theorem positiveValue_nonnegative (i : Nat) : 0 ≤ positiveValue i := by
  unfold positiveValue
  positivity

theorem value_monotone : Monotone value := by
  intro i j hij
  unfold value
  split_ifs with hi hj
  · apply neg_le_neg
    exact positiveValue_strictMono.monotone (show half-1-j ≤ half-1-i by omega)
  · exact (neg_nonpos.mpr (positiveValue_nonnegative _)).trans (positiveValue_nonnegative _)
  · omega
  · exact positiveValue_strictMono.monotone (show i-half ≤ j-half by omega)

def midpoint (i : Nat) : ℚ := (value (i-1)+value i)/2

theorem midpoint_monotone : Monotone midpoint := by
  intro i j hij
  have hleft := value_monotone (show i-1 ≤ j-1 by omega)
  have hright := value_monotone hij
  unfold midpoint
  linarith

theorem value_magnitude (i : Code) :
    value i.val = if i.val < half then -IEEEPositive.value (magnitude i)
      else IEEEPositive.value (magnitude i) := by
  unfold value positiveValue IEEEPositive.value magnitude
  split_ifs <;> rfl

def fields (i : Code) : Model FloatFormat.binary64 :=
  let code := magnitude i
  if i.val < half then Model.neg (IEEEPositive.fields (code.val/IEEEPositive.significands)
    (code.val%IEEEPositive.significands))
  else IEEEPositive.fields (code.val/IEEEPositive.significands) (code.val%IEEEPositive.significands)

theorem fields_finite (i : Code) : Model.isFinite (fields i) = true := by
  dsimp only [fields]
  split_ifs
  · rw [Model.isFinite_neg]
    exact IEEEPositive.fields_finite _ _ (IEEEPositive.exponent_bound _) (IEEEPositive.fraction_bound _)
  · exact IEEEPositive.fields_finite _ _ (IEEEPositive.exponent_bound _) (IEEEPositive.fraction_bound _)

theorem fields_canonical (i : Code) : Model.IsModelCanonical (fields i) := by
  have he := IEEEPositive.exponent_bound (magnitude i)
  dsimp only [fields]
  split_ifs
  · unfold IEEEPositive.fields
    rw [Model.neg_ofFields_of_supportsSignedZero FloatFormat.binary64 (by decide)]
    simp only [Bool.not_false]
    constructor
    intro hExp _
    have hNat := congrArg BitVec.toNat hExp
    rw [Model.unpackExponent_toNat,Model.expField_ofFields_of_lt FloatFormat.binary64 true
      ((magnitude i).val/IEEEPositive.significands) ((magnitude i).val%IEEEPositive.significands)
      (by change (magnitude i).val/IEEEPositive.significands < 2048; omega)] at hNat
    change (magnitude i).val/IEEEPositive.significands = 2047 at hNat
    omega
  · exact IEEEUnit.fields_canonical_finite _ _ he

theorem native_model (i : Code) : IEEE.model (native i) = fields i := by
  have he : native i = Float.ofModel (Model.toFloatModel (fields i)) := by
    with_unfolding_all
      unfold native fields
      split_ifs <;> rfl
  rw [he]
  change Model.ofFloatModel (Model.toFloatModel (fields i)) = fields i
  rw [Model.ofFloatModel_toFloatModel]
  exact Model.canonicalizeModel_eq_self _ (fields_canonical i)

theorem native_finite (i : Code) : (native i).isFinite = true := by
  rw [← IEEE.finite_model,native_model]
  exact fields_finite i

theorem native_real (i : Code) : IEEE.real (native i) = (value i.val : ℝ) := by
  unfold IEEE.real
  rw [native_model,value_magnitude]
  dsimp only [fields]
  split_ifs
  · rw [Model.toReal_neg _ (IEEEPositive.fields_finite _ _
      (IEEEPositive.exponent_bound _) (IEEEPositive.fraction_bound _)),IEEEPositive.fields_real,Rat.cast_neg]
  · exact IEEEPositive.fields_real _

theorem negative_midpoint (i : Code) (hi : i.val < half) (hpos : 0 < i.val) :
    midpoint i.val = -(IEEEPositive.value (magnitude i)+
      positiveValue ((magnitude i).val+1))/2 := by
  have him : i.val-1 < half := by omega
  unfold midpoint value
  rw [ite_eq_left hi,ite_eq_left him]
  have he : half-1-(i.val-1) = (magnitude i).val+1 := by
    simp only [magnitude,hi,↓reduceIte]
    omega
  rw [he]
  have hv : positiveValue (half-1-i.val) = IEEEPositive.value (magnitude i) := by
    simp only [positiveValue,IEEEPositive.value,magnitude,hi,↓reduceIte]
  rw [hv]
  ring

theorem positive_midpoint (i : Code) (hi : half < i.val) :
    midpoint i.val = IEEEPositive.lowerMidpoint (magnitude i) := by
  have him : ¬i.val-1 < half := by omega
  have hin : ¬i.val < half := not_lt.mpr hi.le
  unfold midpoint value IEEEPositive.lowerMidpoint IEEEPositive.predecessor
  simp only [hin,him,↓reduceIte]
  have he : i.val-1-half = (i.val-half)-1 := by omega
  rw [he]
  simp only [positiveValue,IEEEPositive.value,magnitude,hin,↓reduceIte]

theorem zero_boundary : midpoint half = 0 := by
  have hh := half_positive
  have him : half-1 < half := by omega
  simp only [midpoint,value,him,lt_irrefl,↓reduceIte,Nat.sub_self]
  ring

end Stochastic.Numeric.IEEESigned
