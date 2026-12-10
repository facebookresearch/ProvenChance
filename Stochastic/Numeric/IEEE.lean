-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric
public import FloatLib.Floats.Formats.IEEE754.Native.Roundoff
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Summation
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.MixedError.Rounding

@[expose] public section

/-!
# Native IEEE arithmetic through FloatLib

The native adapter is a theorem about Lean's `Float.Model`. FloatLib supplies
the IEEE round-to-nearest bounds, including underflow and overflow conditions.
Compilation and the machine's agreement with that model remain trusted.

The rational decoder is proved to agree with FloatLib's exact interpretation.
The rounding bounds below do not compare to an exact-shadow execution.
-/

namespace Stochastic.Numeric.IEEE

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.ExecFloat.Binary

def model (x : Float) : Model FloatFormat.binary64 := Model.ofFloatModel x.toModel

noncomputable def real (x : Float) : ℝ := Model.toReal (model x)

/-- Both decoders read the stored bits, including signed zero. -/
theorem rationalValue_eq_model (x : Float) : rationalValue x = Model.toRat? (model x) := by
  unfold model
  rw [Model.toRat?, Model.toDyadic?_ieee_eq_model _ (by decide), Model.toModel_ofFloatModel]
  cases h : x.toModel.unpack with
  | zero sign =>
    cases sign <;> simp [rationalValue, h, Model.unpackedToDyadic?, Model.modelSignBit,
      FloatLib.Numerics.Dyadic.toRat, FloatLib.Numerics.Dyadic.signedSignificand]
  | infinity sign => simp [rationalValue, h, Model.unpackedToDyadic?]
  | notANumber => simp [rationalValue, h, Model.unpackedToDyadic?]
  | finite sign mantissa exponent normalized =>
    cases sign <;> cases exponent <;>
      simp [rationalValue, h, dyadic, Model.unpackedToDyadic?, Model.modelSignBit,
        FloatLib.Numerics.Dyadic.toRat, FloatLib.Numerics.Dyadic.signedSignificand,
        Rat.ofInt_eq_cast, zpow_negSucc, div_eq_mul_inv]

theorem real_of_decode {x : Float} {q : ℚ} (h : rationalValue x = some q) : real x = (q : ℝ) :=
  Model.Algebraic.toReal_of_toRat?_eq_some ((rationalValue_eq_model x) ▸ h)

/-- Exact stored-bit observation. Exceptional values have the model's total
zero observation; numerical entry points must separately prove finiteness. -/
def observed (x : Float) : ℚ := (rationalValue x).getD 0

theorem observed_cast (x : Float) : (observed x : ℝ) = real x := by
  rw [observed, rationalValue_eq_model]
  exact Model.cast_toRat_eq_toReal (model x)

theorem finite_model (x : Float) : Model.isFinite (model x) = x.isFinite :=
  isFinite_ofFloat x

theorem finite_of_decode {x : Float} {q : ℚ} (h : rationalValue x = some q) : x.isFinite = true := by
  rw [← finite_model]
  exact Model.Algebraic.isFinite_of_toRat?_eq_some ((rationalValue_eq_model x) ▸ h)

theorem model_add {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    model (x + y) = Model.add (model x) (model y) :=
  toModel_ofFloat_add_of_isFinite x y hx hy

/-- A bound on the exact sum proves the native operation cannot overflow. -/
theorem finite_add {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hrange : |real x + real y| ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    (x + y).isFinite = true := by
  have h := Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite (model x) (model y)
    (by decide) ((finite_model x).trans hx) ((finite_model y).trans hy) hrange
  rw [← model_add hx hy, finite_model] at h
  exact h

/-- The usual local relative-error model for a finite native sum. -/
theorem add_roundoff {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hout : (x + y).isFinite = true) :
    |real (x + y) - (real x + real y)| ≤
      Model.unitRoundoffAt FloatFormat.binary64 * |real x + real y| := by
  have hf : Model.isFinite (Model.add (model x) (model y)) = true := by
    rw [← model_add hx hy, finite_model]
    exact hout
  have h := Model.abs_toReal_add_sub_le_unitRoundoffAt (model x) (model y) (by decide) hf
  rw [← model_add hx hy] at h
  exact h

/-- This sharper bound supplies a conservative range invariant for streaming sums. -/
theorem add_error_le_right {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hout : (x + y).isFinite = true) :
    |real (x + y) - (real x + real y)| ≤ |real y| := by
  have hf : Model.isFinite (Model.add (model x) (model y)) = true := by
    rw [← model_add hx hy, finite_model]
    exact hout
  have h := Model.abs_toReal_add_sub_le_abs_right (model x) (model y) (by decide) hf
  rw [← model_add hx hy] at h
  exact h

theorem real_zero : real (0.0 : Float) = 0 := by
  have h : rationalValue (0.0 : Float) = some 0 := by decide
  exact_mod_cast real_of_decode h

theorem finite_zero : (0.0 : Float).isFinite = true := by decide

theorem model_div {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true) :
    model (x / y) = Model.div (model x) (model y) :=
  toModel_ofFloat_div_of_isFinite x y hx hy

/-- The divisor and the range of the exact quotient are checked before the
operation. These premises rule out both division by zero and overflow. -/
theorem finite_div {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hy0 : real y ≠ 0)
    (hrange : |real x / real y| ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64)) :
    (x / y).isFinite = true := by
  have hz : Model.isZero (model y) = false := by
    cases h : Model.isZero (model y) with
    | false => rfl
    | true => exact False.elim (hy0 (Model.toReal_eq_zero_of_isZero (model y) h))
  have h := Model.isFinite_div_of_abs_div_le_posMaxFinite (model x) (model y)
    (by decide) ((finite_model x).trans hx) ((finite_model y).trans hy) hz hrange
  rw [← model_div hx hy, finite_model] at h
  exact h

/-- Native division has the standard relative error plus half a subnormal
spacing. The absolute term is essential when the quotient underflows. -/
theorem div_roundoff {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hout : (x / y).isFinite = true) :
    |real (x / y) - real x / real y| ≤
      Model.unitRoundoffAt FloatFormat.binary64 * |real x / real y| +
        Model.underflowErrorAt FloatFormat.binary64 := by
  have hf : Model.isFinite (Model.div (model x) (model y)) = true := by
    rw [← model_div hx hy, finite_model]
    exact hout
  have h := (Model.div_rounding (x := model x) (y := model y) (by decide)
    ((finite_model y).trans hy) hf).bound
  rw [← model_div hx hy] at h
  exact h

end Stochastic.Numeric.IEEE
