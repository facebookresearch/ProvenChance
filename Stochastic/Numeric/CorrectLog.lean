-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEE
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.CorrectlyRounded
@[expose] public section
namespace Stochastic.CorrectLogFloat
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.ExecFloat

/-- The executable log uses the proved correctly rounded algorithm, including
its exact-comparison completion when enclosure search does not settle. -/
def log (x : Float) : Float := Binary.toFloat (Binary.CorrectlyRounded.log ((Binary.ofFloat x : FloatLib.Floats.Binary64)))

theorem real_binary (x : Float) : Numeric.IEEE.real x=Binary.toReal (Binary.ofFloat x : FloatLib.Floats.Binary64) := by
  change Model.toReal (Model.ofFloatModel x.toModel)=Model.toReal (Binary.toModel (Binary.ofFloat x : FloatLib.Floats.Binary64))
  rw [Binary.toModel_ofFloat]
  rfl

theorem log_real (x : Float) : Numeric.IEEE.real (log x)=
    Binary.toReal (Binary.CorrectlyRounded.log (Binary.ofFloat x : FloatLib.Floats.Binary64)) := by
  rw [real_binary,log,Binary.toReal_ofFloat_toFloat]

theorem log_finite (x : Float) (finite : x.isFinite=true) (positive : 0<Numeric.IEEE.real x)
    (range : |Real.log (Numeric.IEEE.real x)|<Model.Transcendentals.Certified.overflowThreshold FloatFormat.binary64) :
    (log x).isFinite=true := by
  rw [← Binary.isFinite_ofFloat,log]
  apply Binary.isFinite_ofFloat_toFloat
  apply Binary.CorrectlyRounded.isFinite_log (hformat := by decide)
  · rwa [Binary.isFinite_ofFloat]
  · rwa [← real_binary]
  · rwa [← real_binary]

theorem log_error (x : Float) (finite : x.isFinite=true) (positive : 0<Numeric.IEEE.real x)
    (range : |Real.log (Numeric.IEEE.real x)|<Model.Transcendentals.Certified.overflowThreshold FloatFormat.binary64) :
    |Numeric.IEEE.real (log x)-Real.log (Numeric.IEEE.real x)|≤
      Model.unitRoundoffAt FloatFormat.binary64*|Real.log (Numeric.IEEE.real x)|+
        Model.underflowErrorAt FloatFormat.binary64 := by
  rw [log_real,real_binary]
  exact Binary.CorrectlyRounded.abs_toReal_log_sub_le (by rwa [Binary.isFinite_ofFloat])
    (by rwa [← real_binary]) (by rwa [← real_binary])

end Stochastic.CorrectLogFloat
