-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEEUnit
public import Stochastic.Randomness.FloatLibEntropy
public import Stochastic.Randomness.BinaryMoments
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Policy.StochasticRat
public import FloatLib.Numerics.Quantization.Stochastic.Bits

@[expose] public section

/-! Fixed-input stochastic rounding by checked FloatLib endpoints. The finite-word
threshold has exact rational drift, its bias is at most one word quantum
times the endpoint gap, and every accepted cell produces a finite native
binary64 value for every source word. -/

namespace Stochastic.SRCell

open MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats
open scoped ENNReal

def denominator (fmt : FloatFormat) (x : ℚ) : Nat :=
  (Model.Policy.alignedRatio fmt x.num.natAbs x.den).2

def numerator (fmt : FloatFormat) (x : ℚ) : Nat :=
  (Model.Policy.alignedRatio fmt x.num.natAbs x.den).1 % denominator fmt x

/-- Upper in magnitude. For negative inputs this is the smaller real endpoint. -/
def upper (fmt : FloatFormat) (x : ℚ) : Model fmt := Model.Policy.stochasticRound fmt 0 x

/-- Lower in magnitude, with the input's sign retained at zero. -/
def lower (fmt : FloatFormat) (x : ℚ) : Model fmt :=
  Model.Policy.stochasticRound fmt (denominator fmt x-1) x

def upperValue (fmt : FloatFormat) (x : ℚ) : ℚ := (Model.toRat? (upper fmt x)).getD 0

def lowerValue (fmt : FloatFormat) (x : ℚ) : ℚ := (Model.toRat? (lower fmt x)).getD 0

def probability (fmt : FloatFormat) (x : ℚ) : ℚ := (numerator fmt x : ℚ)/denominator fmt x

/-- The actual FloatLib endpoints are checked for finiteness and for their
exact rational interpolation. This also checks subnormal and clipped cells. -/
def Valid (fmt : FloatFormat) (x : ℚ) : Prop :=
  0 < denominator fmt x ∧ Model.isFinite (lower fmt x) = true ∧
    Model.isFinite (upper fmt x) = true ∧
    probability fmt x*upperValue fmt x+(1-probability fmt x)*lowerValue fmt x = x

instance (fmt : FloatFormat) (x : ℚ) : Decidable (Valid fmt x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

structure Cell (fmt : FloatFormat) where
  input : ℚ
  valid : Valid fmt input

def checked (fmt : FloatFormat) (x : ℚ) : Option (Cell fmt) :=
  if h : Valid fmt x then some ⟨x,h⟩ else none

theorem checked_input {fmt : FloatFormat} {x : ℚ} {cell : Cell fmt}
    (h : checked fmt x = some cell) : cell.input = x := by
  unfold checked at h
  split_ifs at h with hv
  · exact congrArg Cell.input (Option.some.inj h).symm

def Cell.cut {fmt : FloatFormat} (cell : Cell fmt) : Nat :=
  BinaryGenerator.cardinal-numerator fmt cell.input*BinaryGenerator.cardinal/denominator fmt cell.input

def Cell.encoded {fmt : FloatFormat} (cell : Cell fmt) (word : Fin BinaryGenerator.cardinal) : Model fmt :=
  if cell.cut ≤ word.val then upper fmt cell.input else lower fmt cell.input

def Cell.value {fmt : FloatFormat} (cell : Cell fmt) (word : Fin BinaryGenerator.cardinal) : ℚ :=
  if cell.cut ≤ word.val then upperValue fmt cell.input else lowerValue fmt cell.input

def Cell.gap {fmt : FloatFormat} (cell : Cell fmt) : ℚ :=
  |upperValue fmt cell.input-lowerValue fmt cell.input|

theorem Cell.numerator_lt {fmt : FloatFormat} (cell : Cell fmt) :
    numerator fmt cell.input < denominator fmt cell.input :=
  Nat.mod_lt _ cell.valid.1

theorem Cell.probability_bounds {fmt : FloatFormat} (cell : Cell fmt) :
    0 ≤ probability fmt cell.input ∧ probability fmt cell.input ≤ 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply (div_le_one (by exact_mod_cast cell.valid.1 : (0 : ℚ) < denominator fmt cell.input)).mpr
    exact_mod_cast cell.numerator_lt.le

theorem Cell.encoded_finite {fmt : FloatFormat} (cell : Cell fmt) (word : Fin BinaryGenerator.cardinal) :
    Model.isFinite (cell.encoded word) = true := by
  unfold Cell.encoded
  split_ifs
  · exact cell.valid.2.2.1
  · exact cell.valid.2.1

theorem Cell.encoded_value {fmt : FloatFormat} (cell : Cell fmt) (word : Fin BinaryGenerator.cardinal) :
    (Model.toRat? (cell.encoded word)).getD 0 = cell.value word := by
  unfold Cell.encoded Cell.value
  split_ifs <;> rfl

theorem Cell.encoded_decode {fmt : FloatFormat} (cell : Cell fmt) (word : Fin BinaryGenerator.cardinal) :
    Model.toRat? (cell.encoded word) = some (cell.value word) := by
  obtain ⟨value,hvalue,_⟩ := Model.Algebraic.exists_toRat?_of_isFinite (cell.encoded_finite word)
  have hv := cell.encoded_value word
  simp only [hvalue,Option.getD_some] at hv
  exact hvalue.trans (congrArg some hv)

/-- Construct the two native endpoints and threshold once, then reuse the
closure on every word. Query execution uses a comparison and a Float choice. -/
def Cell.runtime (cell : Cell FloatFormat.binary64) : Fin BinaryGenerator.cardinal → Float :=
  let up := Float.ofModel (Model.toFloatModel (upper FloatFormat.binary64 cell.input))
  let lo := Float.ofModel (Model.toFloatModel (lower FloatFormat.binary64 cell.input))
  let cut := cell.cut
  fun word => if cut ≤ word.val then up else lo

theorem Cell.runtime_observed (cell : Cell FloatFormat.binary64) (word : Fin BinaryGenerator.cardinal) :
    Numeric.IEEE.observed (cell.runtime word) = cell.value word := by
  unfold Cell.runtime Cell.value Numeric.IEEE.observed
  split_ifs <;> rw [Numeric.IEEEUnit.native_model_decoding] <;> rfl

theorem Cell.runtime_decode (cell : Cell FloatFormat.binary64) (word : Fin BinaryGenerator.cardinal) :
    Numeric.rationalValue (cell.runtime word) = some (cell.value word) := by
  have h : Numeric.rationalValue (cell.runtime word) = Model.toRat? (cell.encoded word) := by
    unfold Cell.runtime Cell.encoded
    split_ifs <;> rw [Numeric.IEEEUnit.native_model_decoding]
  exact h.trans (cell.encoded_decode word)

theorem Cell.runtime_finite (cell : Cell FloatFormat.binary64) (word : Fin BinaryGenerator.cardinal) :
    (cell.runtime word).isFinite = true := Numeric.IEEE.finite_of_decode (cell.runtime_decode word)

theorem Cell.error_bound {fmt : FloatFormat} (cell : Cell fmt) (word : Fin BinaryGenerator.cardinal) :
    |cell.value word-cell.input| ≤ cell.gap := by
  have hp := cell.probability_bounds
  have hm := cell.valid.2.2.2
  rw [← hm]
  unfold Cell.value Cell.gap
  split_ifs
  · have he : upperValue fmt cell.input-
        (probability fmt cell.input*upperValue fmt cell.input+
          (1-probability fmt cell.input)*lowerValue fmt cell.input) =
        (1-probability fmt cell.input)*(upperValue fmt cell.input-lowerValue fmt cell.input) := by ring
    rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  · have he : lowerValue fmt cell.input-
        (probability fmt cell.input*upperValue fmt cell.input+
          (1-probability fmt cell.input)*lowerValue fmt cell.input) =
        -probability fmt cell.input*(upperValue fmt cell.input-lowerValue fmt cell.input) := by ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg hp.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hp.2

end Stochastic.SRCell

namespace Stochastic.SRCell

open MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats
open FloatLib.Numerics.Quantization.Stochastic

def Cell.roundProbability {fmt : FloatFormat} (cell : Cell fmt) : ℚ :=
  (numerator fmt cell.input*BinaryGenerator.cardinal/denominator fmt cell.input : Nat)/
    (BinaryGenerator.cardinal : ℚ)

def Cell.drift {fmt : FloatFormat} (cell : Cell fmt) : ℚ :=
  (cell.roundProbability-probability fmt cell.input)*
    (upperValue fmt cell.input-lowerValue fmt cell.input)

theorem Cell.value_as_carry {fmt : FloatFormat} (cell : Cell fmt) (word : Fin BinaryGenerator.cardinal) :
    (cell.value word : ℝ) = (lowerValue fmt cell.input : ℝ)+
      ((upperValue fmt cell.input : ℝ)-(lowerValue fmt cell.input : ℝ))*
        (addTrunc BinaryGenerator.cardinal (denominator fmt cell.input)
          (numerator fmt cell.input) word.val : ℝ) := by
  rw [addTrunc_eq _ _ _ _ BinaryGenerator.cardinal_positive cell.valid.1
    cell.numerator_lt.le word.isLt]
  unfold Cell.value Cell.cut
  split_ifs <;> simp

theorem Cell.carry_mean {fmt : FloatFormat} (cell : Cell fmt) :
    BinaryMoments.wordProgram.expect (fun word =>
      (addTrunc BinaryGenerator.cardinal (denominator fmt cell.input)
        (numerator fmt cell.input) word.val : ℝ)) = (cell.roundProbability : ℝ) := by
  change (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).expect _ = _
  have h := FloatLibEntropy.uniform_integral BinaryGenerator.cardinal BinaryGenerator.cardinal_positive
    (fun e : Nat => (addTrunc BinaryGenerator.cardinal (denominator fmt cell.input)
      (numerator fmt cell.input) e : ℝ))
  rw [h,addTrunc_mean _ _ _ BinaryGenerator.cardinal_positive
    cell.valid.1 cell.numerator_lt.le]
  simp only [Cell.roundProbability,Rat.cast_div,Rat.cast_natCast]

theorem Cell.value_mean {fmt : FloatFormat} (cell : Cell fmt) :
    BinaryMoments.wordProgram.expect (fun word => (cell.value word : ℝ)) =
      (lowerValue fmt cell.input : ℝ)+
        ((upperValue fmt cell.input : ℝ)-(lowerValue fmt cell.input : ℝ))*(cell.roundProbability : ℝ) := by
  have h := funext (fun word : Fin BinaryGenerator.cardinal => cell.value_as_carry word)
  rw [h,Program.expect_add,Program.expect_const,Program.expect_mul,cell.carry_mean]

theorem Cell.mean_error {fmt : FloatFormat} (cell : Cell fmt) :
    BinaryMoments.wordProgram.expect (fun word => ((cell.value word-cell.input : ℚ) : ℝ)) =
      (cell.drift : ℝ) := by
  simp only [Rat.cast_sub]
  rw [Program.expect_sub,Program.expect_const,cell.value_mean]
  have h := congrArg (fun value : ℚ => (value : ℝ)) cell.valid.2.2.2
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one] at h
  simp only [Cell.drift,Rat.cast_mul,Rat.cast_sub]
  linarith [h]

theorem Cell.drift_bound {fmt : FloatFormat} (cell : Cell fmt) :
    |(cell.drift : ℝ)| ≤ (cell.gap : ℝ)/(BinaryGenerator.cardinal : ℝ) := by
  have hb := bits_bias_bounds 32 (denominator fmt cell.input) (numerator fmt cell.input)
    cell.valid.1 cell.numerator_lt.le
  have he : (cell.roundProbability : ℝ)-(probability fmt cell.input : ℝ) =
      (entropyLaw (2^32)).real {e | 2^32-numerator fmt cell.input*2^32/denominator fmt cell.input ≤ e}-
        (numerator fmt cell.input : ℝ)/denominator fmt cell.input := by
    rw [entropyLaw_addTrunc _ _ _ cell.numerator_lt.le]
    simp only [Cell.roundProbability,probability,Rat.cast_div,Rat.cast_natCast,BinaryGenerator.cardinal]
  rw [← he] at hb
  have hab : |(cell.roundProbability : ℝ)-(probability fmt cell.input : ℝ)| ≤
      1/(BinaryGenerator.cardinal : ℝ) := by
    rw [abs_of_nonpos hb.2]
    simpa only [BinaryGenerator.cardinal,Nat.cast_pow,Nat.cast_ofNat,neg_neg] using
      neg_le_neg hb.1.le
  simp only [Cell.drift,Rat.cast_mul,Rat.cast_sub,abs_mul,Cell.gap,Rat.cast_abs]
  calc
    _ ≤ (1/(BinaryGenerator.cardinal : ℝ))*
        |(upperValue fmt cell.input : ℝ)-(lowerValue fmt cell.input : ℝ)| :=
      mul_le_mul_of_nonneg_right hab (abs_nonneg _)
    _ = _ := by ring

end Stochastic.SRCell
