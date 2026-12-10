-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.NativeLaw
public import Stochastic.Sampling.PartialCompletion
@[expose] public section
set_option exponentiation.threshold 4096
namespace Stochastic.GaussianQuantile
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def fallback : Float := Float.ofBits 0

def totalOutput (source : EntropyVector.Words 4) : Float :=
  PartialRoundLaw.complete fallback (nativeOutput source)

def totalProgram : Program Float := nativeProgram.map (PartialRoundLaw.complete fallback)

theorem fallback_finite : fallback.isFinite = true := by with_unfolding_all decide

theorem totalOutput_finite (source : EntropyVector.Words 4) : (totalOutput source).isFinite = true := by
  cases hi : nativeOutput source with
  | none =>
    simp only [totalOutput,hi,PartialRoundLaw.complete,Option.getD_none]
    exact fallback_finite
  | some value =>
    simp only [totalOutput,hi,PartialRoundLaw.complete,Option.getD_some]
    exact native_success_finite source value hi

theorem totalProgram_law : totalProgram.law = (EntropyVector.seedProgram 4).law.map totalOutput := by
  rw [totalProgram,Program.law_map,nativeProgram_law,PMF.map_comp]
  rfl

theorem total_law (s : Set Float) : totalProgram.law.toMeasure s =
    (nativeProgram.law.toMeasure.map (PartialRoundLaw.complete fallback)) s := by
  rw [totalProgram,Program.law_map,← PMF.toMeasure_map _ _ (Measurable.of_discrete)]

/-- A finite total output with a certified all-event law error at most 2^-128. -/
theorem total_event_upper (s : Set Float) : totalProgram.law.toMeasure s ≤
    ((gaussianReal 0 (1 : ℝ≥0)).map (IEEEUniform.ieeeRounded .nearest)) s+
      ENNReal.ofReal (1/2^128) := by
  rw [total_law,Measure.map_apply (IEEEOracleMeasurable.measurable_ieeeRounded .nearest)
    (MeasurableSet.of_discrete)]
  exact (PartialRoundLaw.completed_le_target_add_failure nativeCoupling _
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) nativeCoupling_sound fallback s).trans
      (add_le_add le_rfl native_failure_two_pow128)

theorem total_event_lower (s : Set Float) :
    ((gaussianReal 0 (1 : ℝ≥0)).map (IEEEUniform.ieeeRounded .nearest)) s ≤
      totalProgram.law.toMeasure s+ENNReal.ofReal (1/2^128) := by
  rw [total_law,Measure.map_apply (IEEEOracleMeasurable.measurable_ieeeRounded .nearest)
    (MeasurableSet.of_discrete)]
  exact (PartialRoundLaw.target_le_completed_add_failure nativeCoupling _
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) nativeCoupling_sound fallback s).trans
      (add_le_add le_rfl native_failure_two_pow128)

def sampleFromSource (readBytes : USize → IO ByteArray) : IO Float := do
  return totalOutput (← EntropyVector.fromSource readBytes 4)

def sample : IO Float := sampleFromSource IO.getRandomBytes

end Stochastic.GaussianQuantile
