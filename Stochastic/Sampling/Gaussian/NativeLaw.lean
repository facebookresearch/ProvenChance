-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.AcceptedRound
public import Stochastic.Numeric.FloatCountable
@[expose] public section
set_option exponentiation.threshold 4096
namespace Stochastic.GaussianQuantile
open MeasureTheory ProbabilityTheory PartialCDFSearch Set
open scoped ENNReal NNReal

def nativeTicket (ticket : Fin (2^256)) : Option Float :=
  (ticketOutput ticket).map Numeric.IEEESigned.native

def nativeOutput (source : EntropyVector.Words 4) : Option Float :=
  (wordsOutput source).map Numeric.IEEESigned.native

def nativeProgram : Program (Option Float) := program.map (Option.map Numeric.IEEESigned.native)

theorem nativeProgram_law : nativeProgram.law = (EntropyVector.seedProgram 4).law.map nativeOutput := by
  rw [nativeProgram,Program.law_map,program,Program.law_map,PMF.map_comp]
  rfl

theorem native_success_finite (source : EntropyVector.Words 4) (value : Float)
    (hv : nativeOutput source = some value) : value.isFinite = true := by
  cases hi : wordsOutput source with
  | none =>
    simp only [nativeOutput,hi,Option.map_none] at hv
    cases hv
  | some i =>
    simp only [nativeOutput,hi,Option.map_some,Option.some.injEq] at hv
    rw [← hv]
    exact Numeric.IEEESigned.native_finite i

theorem native_uniform_law : nativeProgram.law.toMeasure =
    Probability.uniformUnit.measure.map (fun u => nativeTicket (UnitUniform.index (2^256) (by positivity) u)) := by
  rw [nativeProgram,Program.law_map,← PMF.toMeasure_map _ _ (Measurable.of_discrete),program_law,
    gatedImplementation_law,Measure.map_map (Measurable.of_discrete) (by fun_prop)]
  with_unfolding_all rfl

noncomputable def fromReal (x : ℝ) : Option Float :=
  nativeTicket (UnitUniform.index (2^256) (by positivity) (GaussianCDF.cdf x))

@[fun_prop] theorem measurable_fromReal : Measurable fromReal :=
  (Measurable.of_discrete (f := nativeTicket)).comp
    ((UnitUniform.measurable_index (2^256) (by positivity)).comp GaussianCDF.cdf_measurable)

noncomputable def gaussianSource : Probability ℝ :=
  Probability.ofMeasure (gaussianReal 0 (1 : ℝ≥0))

theorem gaussian_decoder_law : gaussianSource.measure.map fromReal = nativeProgram.law.toMeasure := by
  rw [native_uniform_law]
  change (gaussianReal 0 (1 : ℝ≥0)).map
    ((fun u => nativeTicket (UnitUniform.index (2^256) (by positivity) u)) ∘ GaussianCDF.cdf) = _
  rw [← Measure.map_map (by fun_prop) GaussianCDF.cdf_measurable,GaussianCDF.uniform_law]

noncomputable def nativeCoupling : Coupling gaussianSource (Probability.ofProgram nativeProgram) where
  joint := gaussianSource.map (fun x => (x,fromReal x)) (measurable_id.prodMk measurable_fromReal)
  fst := by
    rw [Probability.map_measure,Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  snd := by
    rw [Probability.map_measure,Measure.map_map measurable_snd (by fun_prop)]
    exact gaussian_decoder_law

theorem nativeCoupling_sound :
    ∀ᵐ xy ∂nativeCoupling.joint.measure, ∀ value,
      xy.2 = some value → IEEEUniform.ieeeRounded .nearest xy.1 = value := by
  change ∀ᵐ xy ∂gaussianSource.measure.map (fun x => (x,fromReal x)), _
  rw [ae_map_iff (by fun_prop) (by stoch_measurability)]
  let : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have h := (countable_range (fun q : ℚ => (q : ℝ))).ae_notMem (gaussianReal 0 (1 : ℝ≥0))
  filter_upwards [h] with x hx
  intro value hv
  change nativeTicket (UnitUniform.index (2^256) (by positivity) (GaussianCDF.cdf x)) = some value at hv
  let ticket := UnitUniform.index (2^256) (by positivity) (GaussianCDF.cdf x)
  change Option.map Numeric.IEEESigned.native (ticketOutput ticket) = some value at hv
  have hu : GaussianCDF.cdf x ∈ Ico (0 : ℝ) 1 :=
    ⟨(GaussianCDF.cdf_positive x).le,GaussianCDF.cdf_lt_one x⟩
  have hc : GaussianCDF.cdf x ∈ UnitUniform.cell ticket := by
    rw [← UnitUniform.preimage_cell (2^256) (by positivity)]
    exact ⟨rfl,hu⟩
  cases hi : ticketOutput ticket with
  | none => simp [hi] at hv
  | some i =>
    have hv' : Numeric.IEEESigned.native i = value := by
      simpa only [hi,Option.map_some,Option.some.injEq] using hv
    exact (accepted_rounds x hx ticket hc i hi).symm.trans hv'

theorem native_failure_two_pow128 : nativeProgram.law.toMeasure {none} ≤
    ENNReal.ofReal (1/2^128) := by
  rw [nativeProgram,Program.law_map,← PMF.toMeasure_map _ _ (Measurable.of_discrete),
    Measure.map_apply (Measurable.of_discrete) (MeasurableSet.singleton none)]
  have he : (Option.map Numeric.IEEESigned.native) ⁻¹' ({none} : Set (Option Float)) =
      ({none} : Set (Option (Fin cells))) := by
    ext value
    cases value <;> simp
  rw [he]
  exact failure_two_pow128

/-- Every event's successful mass is dominated by the true rounded Gaussian law. -/
theorem native_accepted_dominated (s : Set Float) :
    nativeProgram.law.toMeasure (PartialRoundLaw.accepted s) ≤
      ((gaussianReal 0 (1 : ℝ≥0)).map (IEEEUniform.ieeeRounded .nearest)) s := by
  rw [Measure.map_apply (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) (MeasurableSet.of_discrete)]
  exact PartialRoundLaw.accepted_dominated nativeCoupling _
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) nativeCoupling_sound s

/-- Missing rounded-Gaussian event mass is charged to the actual explicit failure. -/
theorem native_target_le_accepted_add_failure (s : Set Float) :
    ((gaussianReal 0 (1 : ℝ≥0)).map (IEEEUniform.ieeeRounded .nearest)) s ≤
      nativeProgram.law.toMeasure (PartialRoundLaw.accepted s)+
        nativeProgram.law.toMeasure {none} := by
  rw [Measure.map_apply (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) (MeasurableSet.of_discrete)]
  exact PartialRoundLaw.target_le_accepted_add_failure nativeCoupling _
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) nativeCoupling_sound s

theorem native_event_bound (s : Set Float) :
    ((gaussianReal 0 (1 : ℝ≥0)).map (IEEEUniform.ieeeRounded .nearest)) s ≤
      nativeProgram.law.toMeasure (PartialRoundLaw.accepted s)+ENNReal.ofReal (1/2^128) :=
  (native_target_le_accepted_add_failure s).trans (add_le_add le_rfl native_failure_two_pow128)

end Stochastic.GaussianQuantile
