-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEERoundingCells
public import Stochastic.Sampling.IEEEPrefixProgram
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedEnclosureProof
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel

@[expose] public section

/-! Full stored-Float distribution identities against FloatLib's IEEE 754
`roundReal`, rather than a rounding function defined only for this sampler.
The encoding proof keeps the sign of rounded-to-zero positive inputs. -/

namespace Stochastic.IEEEUniform

open MeasureTheory Numeric.IEEEUnit
open FloatLib.Floats.Formats.BinaryInterchange

noncomputable def ieeeRounded (mode : Model.IEEERoundingMode) (x : ℝ) : Float :=
  Float.ofModel (Model.toFloatModel (Model.roundReal FloatFormat.binary64 mode x))

theorem fields_real (code : Code) :
    Model.toReal (fields (code.val/significands) (code.val%significands)) = (value code : ℝ) := by
  apply Model.Algebraic.toReal_of_toRat?_eq_some
  have h := decoding code
  rw [native,nativeFields,native_model_decoding] at h
  exact h

theorem native_eq_ieeeRounded (mode : Model.IEEERoundingMode) (code : Code) (x : ℝ)
    (hx : 0 < x) (hround : Model.roundAt FloatFormat.binary64 x mode = (value code : ℝ)) :
    native code = ieeeRounded mode x := by
  have hr := Model.roundReal_roundsTo (fmt := FloatFormat.binary64) mode hx.ne'
  have hnonneg : 0 ≤ (value code : ℝ) := by exact_mod_cast value_nonnegative code
  have hmax : |Model.roundAt FloatFormat.binary64 x mode| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hround,abs_of_nonneg hnonneg]
    exact (by exact_mod_cast value_le_one code : (value code : ℝ) ≤ 1).trans
      (Model.one_le_toReal_posMaxFinite _)
  have hfinite := hr.finite hmax
  have hmodel : fields (code.val/significands) (code.val%significands) =
      Model.roundReal FloatFormat.binary64 mode x := by
    apply Model.eq_of_toReal_eq (fields_finite _ _ (exponent_bound code) (fraction_bound code))
      hfinite.1
    · rw [fields_real code,hfinite.2,hround]
    · intro _
      rw [fields,Model.signBit_ofFields,hr.signBit (by decide),decide_eq_false (not_lt_of_ge hx.le)]
  rw [native,nativeFields,hmodel]
  rfl

theorem native_zero_eq_ieeeRounded (mode : Model.IEEERoundingMode) :
    native zeroEncoding = ieeeRounded mode 0 := by
  change Float.ofModel (Model.toFloatModel (fields 0 0)) =
    Float.ofModel (Model.toFloatModel (Model.roundReal FloatFormat.binary64 mode 0))
  rw [Model.roundReal_zero]
  rw [show fields 0 0 = Model.zero FloatFormat.binary64 false from by with_unfolding_all decide]

theorem roundDown_eq_ieee (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    roundDown x = ieeeRounded .down x := by
  rcases eq_or_lt_of_le hx.1 with he | hpos
  · rw [roundDown,← he,roundDown_zero,native_zero_eq_ieeeRounded]
  · exact native_eq_ieeeRounded .down _ x hpos (roundAt_down_positive x hx hpos)

theorem roundNearestEven_eq_ieee (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    roundNearestEven x = ieeeRounded .nearest x := by
  rcases eq_or_lt_of_le hx.1 with he | hpos
  · rw [roundNearestEven,← he,roundNearestEven_zero,native_zero_eq_ieeeRounded]
  · exact native_eq_ieeeRounded .nearest _ x hpos (roundAt_nearest_positive x hx hpos)

theorem roundDown_eq_ieee_ae :
    roundDown =ᵐ[Probability.uniformUnit.measure] ieeeRounded .down :=
  (ae_restrict_mem measurableSet_Ico).mono (fun x hx => roundDown_eq_ieee x hx)

theorem roundNearestEven_eq_ieee_ae :
    roundNearestEven =ᵐ[Probability.uniformUnit.measure] ieeeRounded .nearest :=
  (ae_restrict_mem measurableSet_Ico).mono (fun x hx => roundNearestEven_eq_ieee x hx)

theorem down_ieee_law :
    ((EntropyVector.seedProgram 17).law.map down).toMeasure =
      Probability.uniformUnit.measure.map (ieeeRounded .down) := by
  rw [down_law]
  exact Measure.map_congr roundDown_eq_ieee_ae

theorem nearest_ieee_law :
    ((EntropyVector.seedProgram 17).law.map nearest).toMeasure =
      Probability.uniformUnit.measure.map (ieeeRounded .nearest) := by
  rw [nearest_even_law]
  exact Measure.map_congr roundNearestEven_eq_ieee_ae

theorem prefix_ieee_law :
    (BitProgram.program IEEEPrefixProgram.uniform).law.toMeasure =
      Probability.uniformUnit.measure.map (ieeeRounded .down) := by
  rw [IEEEPrefixProgram.law]
  exact Measure.map_congr roundDown_eq_ieee_ae

end Stochastic.IEEEUniform
