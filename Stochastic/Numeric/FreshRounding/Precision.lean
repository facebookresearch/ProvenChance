-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.FreshRounding.Native
@[expose] public section

namespace Stochastic.SRCell
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats
open FloatLib.Numerics.Quantization.Stochastic

/-- The bit width is explicit. Width zero gives a deterministic lower
endpoint; positive widths use exactly one ticket from the declared alphabet. -/
def Cell.cutBits {fmt : FloatFormat} (cell : Cell fmt) (r : Nat) : Nat :=
  2^r - numerator fmt cell.input * 2^r / denominator fmt cell.input

def Cell.valueBits {fmt : FloatFormat} (cell : Cell fmt) (r : Nat)
    (word : Fin (2^r)) : ℚ :=
  if cell.cutBits r ≤ word.val then upperValue fmt cell.input else lowerValue fmt cell.input

def Cell.roundProbabilityBits {fmt : FloatFormat} (cell : Cell fmt) (r : Nat) : ℚ :=
  (numerator fmt cell.input * 2^r / denominator fmt cell.input : Nat) / (2^r : ℚ)

def Cell.driftBits {fmt : FloatFormat} (cell : Cell fmt) (r : Nat) : ℚ :=
  (cell.roundProbabilityBits r - probability fmt cell.input) *
    (upperValue fmt cell.input - lowerValue fmt cell.input)

def Cell.runtimeBits (cell : Cell FloatFormat.binary64) (r : Nat) : Fin (2^r) → Float :=
  let up := Float.ofModel (Model.toFloatModel (upper FloatFormat.binary64 cell.input))
  let lo := Float.ofModel (Model.toFloatModel (lower FloatFormat.binary64 cell.input))
  let cut := cell.cutBits r
  fun word => if cut ≤ word.val then up else lo

theorem Cell.runtimeBits_decode (cell : Cell FloatFormat.binary64) (r : Nat)
    (word : Fin (2^r)) :
    Numeric.rationalValue (cell.runtimeBits r word) = some (cell.valueBits r word) := by
  unfold Cell.runtimeBits Cell.valueBits
  split_ifs
  · rw [Numeric.IEEEUnit.native_model_decoding]
    obtain ⟨value, decoded, _⟩ := Model.Algebraic.exists_toRat?_of_isFinite cell.valid.2.2.1
    simp only [upperValue, decoded, Option.getD_some]
  · rw [Numeric.IEEEUnit.native_model_decoding]
    obtain ⟨value, decoded, _⟩ := Model.Algebraic.exists_toRat?_of_isFinite cell.valid.2.1
    simp only [lowerValue, decoded, Option.getD_some]

theorem Cell.runtimeBits_finite (cell : Cell FloatFormat.binary64) (r : Nat)
    (word : Fin (2^r)) : (cell.runtimeBits r word).isFinite = true :=
  Numeric.IEEE.finite_of_decode (cell.runtimeBits_decode r word)

theorem Cell.valueBits_as_carry {fmt : FloatFormat} (cell : Cell fmt) (r : Nat)
    (word : Fin (2^r)) :
    (cell.valueBits r word : ℝ) = (lowerValue fmt cell.input : ℝ) +
      ((upperValue fmt cell.input : ℝ) - (lowerValue fmt cell.input : ℝ)) *
        (addTrunc (2^r) (denominator fmt cell.input) (numerator fmt cell.input) word.val : ℝ) := by
  rw [addTrunc_eq _ _ _ _ (by positivity) cell.valid.1 cell.numerator_lt.le word.isLt]
  unfold Cell.valueBits Cell.cutBits
  split_ifs <;> simp

theorem Cell.carryBits_mean {fmt : FloatFormat} (cell : Cell fmt) (r : Nat) :
    (Program.uniform (2^r) (by positivity)).expect (fun word =>
      (addTrunc (2^r) (denominator fmt cell.input) (numerator fmt cell.input) word.val : ℝ)) =
        (cell.roundProbabilityBits r : ℝ) := by
  have integral := FloatLibEntropy.uniform_integral (2^r) (by positivity)
    (fun e : Nat => (addTrunc (2^r) (denominator fmt cell.input)
      (numerator fmt cell.input) e : ℝ))
  rw [integral, addTrunc_mean _ _ _ (by positivity) cell.valid.1 cell.numerator_lt.le]
  simp only [Cell.roundProbabilityBits, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]

theorem Cell.valueBits_mean {fmt : FloatFormat} (cell : Cell fmt) (r : Nat) :
    (Program.uniform (2^r) (by positivity)).expect (fun word => (cell.valueBits r word : ℝ)) =
      (lowerValue fmt cell.input : ℝ) +
        ((upperValue fmt cell.input : ℝ) - (lowerValue fmt cell.input : ℝ)) *
          (cell.roundProbabilityBits r : ℝ) := by
  rw [funext (cell.valueBits_as_carry r), Program.expect_add, Program.expect_const,
    Program.expect_mul, cell.carryBits_mean]

theorem Cell.mean_errorBits {fmt : FloatFormat} (cell : Cell fmt) (r : Nat) :
    (Program.uniform (2^r) (by positivity)).expect
      (fun word => ((cell.valueBits r word - cell.input : ℚ) : ℝ)) =
        (cell.driftBits r : ℝ) := by
  simp only [Rat.cast_sub]
  rw [Program.expect_sub, Program.expect_const, cell.valueBits_mean]
  have interpolation := congrArg (fun value : ℚ => (value : ℝ)) cell.valid.2.2.2
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at interpolation
  simp only [Cell.driftBits, Rat.cast_mul, Rat.cast_sub]
  linarith

/-- This bound uses the actual finite-bit probability, including its bias.
It applies to signed and subnormal cells through the checked endpoints. -/
theorem Cell.driftBits_bound {fmt : FloatFormat} (cell : Cell fmt) (r : Nat) :
    |(cell.driftBits r : ℝ)| ≤ (cell.gap : ℝ) / (2^r : ℝ) := by
  have bias := bits_bias_bounds r (denominator fmt cell.input) (numerator fmt cell.input)
    cell.valid.1 cell.numerator_lt.le
  have identity : (cell.roundProbabilityBits r : ℝ) - (probability fmt cell.input : ℝ) =
      (entropyLaw (2^r)).real {e | 2^r - numerator fmt cell.input * 2^r /
        denominator fmt cell.input ≤ e} - (numerator fmt cell.input : ℝ) / denominator fmt cell.input := by
    rw [entropyLaw_addTrunc _ _ _ cell.numerator_lt.le]
    simp only [Cell.roundProbabilityBits, probability, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [← identity] at bias
  have absolute : |(cell.roundProbabilityBits r : ℝ) - (probability fmt cell.input : ℝ)| ≤
      1 / (2^r : ℝ) := by
    rw [abs_of_nonpos bias.2]
    simpa only [neg_neg] using (neg_le_neg bias.1.le)
  simp only [Cell.driftBits, Rat.cast_mul, Rat.cast_sub, abs_mul, Cell.gap, Rat.cast_abs]
  calc
    _ ≤ (1/(2^r : ℝ)) *
        |(upperValue fmt cell.input : ℝ) - (lowerValue fmt cell.input : ℝ)| :=
      mul_le_mul_of_nonneg_right absolute (abs_nonneg _)
    _ = _ := by ring

theorem Cell.errorBits_bound {fmt : FloatFormat} (cell : Cell fmt) (r : Nat)
    (word : Fin (2^r)) : |cell.valueBits r word - cell.input| ≤ cell.gap := by
  have probabilityBounds := cell.probability_bounds
  rw [← cell.valid.2.2.2]
  unfold Cell.valueBits Cell.gap
  split_ifs
  · have identity : upperValue fmt cell.input -
        (probability fmt cell.input * upperValue fmt cell.input +
          (1-probability fmt cell.input) * lowerValue fmt cell.input) =
        (1-probability fmt cell.input) * (upperValue fmt cell.input-lowerValue fmt cell.input) := by ring
    rw [identity, abs_mul, abs_of_nonneg (sub_nonneg.mpr probabilityBounds.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  · have identity : lowerValue fmt cell.input -
        (probability fmt cell.input * upperValue fmt cell.input +
          (1-probability fmt cell.input) * lowerValue fmt cell.input) =
        -probability fmt cell.input * (upperValue fmt cell.input-lowerValue fmt cell.input) := by ring
    rw [identity, abs_mul, abs_neg, abs_of_nonneg probabilityBounds.1]
    exact mul_le_of_le_one_left (abs_nonneg _) probabilityBounds.2

/-- The existing 32-bit implementation is the exact specialization. -/
theorem Cell.runtimeBits_32 (cell : Cell FloatFormat.binary64) :
    cell.runtimeBits 32 = cell.runtime := rfl

theorem Cell.valueBits_32 {fmt : FloatFormat} (cell : Cell fmt)
    (word : Fin BinaryGenerator.cardinal) : cell.valueBits 32 word = cell.value word := rfl

theorem Cell.driftBits_32 {fmt : FloatFormat} (cell : Cell fmt) :
    cell.driftBits 32 = cell.drift := rfl

end Stochastic.SRCell
