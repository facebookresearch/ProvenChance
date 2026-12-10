-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BoundedIEEE.Native
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.BoundedIEEESampler
open MeasureTheory ProbabilityTheory PartialCDFSearch Set
open scoped ENNReal NNReal

/-- A mathematical law certificate for an executable rational oracle. A concrete
distribution supplies proofs of uniform CDF transport and actual IEEE refinement. -/
structure Model (cfg : Config) where
  source : Probability ℝ
  cdf : ℝ → ℝ
  cdf_measurable : Measurable cdf
  uniform_law : source.measure.map cdf = Probability.uniformUnit.measure
  accepted_rounds : ∀ᵐ x ∂source.measure, ∀ ticket : Fin (2^256),
    cdf x ∈ UnitUniform.cell ticket → ∀ i : Fin cells,
    ticketOutput cfg ticket = some i →
      Numeric.IEEESigned.native i = IEEEUniform.ieeeRounded .nearest x

noncomputable def fromReal (cfg : Config) (model : Model cfg) (x : ℝ) : Option Float :=
  nativeTicket cfg (UnitUniform.index (2^256) (by positivity) (model.cdf x))

theorem measurable_fromReal (cfg : Config) (model : Model cfg) : Measurable (fromReal cfg model) :=
  (Measurable.of_discrete (f := nativeTicket cfg)).comp
    ((UnitUniform.measurable_index (2^256) (by positivity)).comp model.cdf_measurable)

theorem decoder_law (cfg : Config) (model : Model cfg) :
    model.source.measure.map (fromReal cfg model) = (nativeProgram cfg).law.toMeasure := by
  rw [native_uniform_law]
  change model.source.measure.map
    ((fun u => nativeTicket cfg (UnitUniform.index (2^256) (by positivity) u)) ∘ model.cdf) = _
  rw [← Measure.map_map (by fun_prop) model.cdf_measurable,model.uniform_law]

theorem measurable_graph (cfg : Config) (model : Model cfg) :
    Measurable (fun x => (x,fromReal cfg model x)) :=
  measurable_id.prodMk (measurable_fromReal cfg model)

noncomputable def nativeCoupling (cfg : Config) (model : Model cfg) :
    Coupling model.source (Probability.ofProgram (nativeProgram cfg)) where
  joint := model.source.map (fun x => (x,fromReal cfg model x))
    (measurable_graph cfg model)
  fst := by
    rw [Probability.map_measure,Measure.map_map measurable_fst (measurable_graph cfg model)]
    exact Measure.map_id
  snd := by
    rw [Probability.map_measure,Measure.map_map measurable_snd (measurable_graph cfg model)]
    exact decoder_law cfg model

theorem cdf_unit_ae (cfg : Config) (model : Model cfg) :
    ∀ᵐ x ∂model.source.measure, model.cdf x ∈ Ico (0 : ℝ) 1 := by
  have h : ∀ᵐ u ∂Probability.uniformUnit.measure, u ∈ Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  rw [← model.uniform_law] at h
  rw [ae_map_iff model.cdf_measurable.aemeasurable (by stoch_measurability)] at h
  exact h

theorem nativeCoupling_sound (cfg : Config) (model : Model cfg) :
    ∀ᵐ xy ∂(nativeCoupling cfg model).joint.measure, ∀ value,
      xy.2 = some value → IEEEUniform.ieeeRounded .nearest xy.1 = value := by
  change ∀ᵐ xy ∂model.source.measure.map (fun x => (x,fromReal cfg model x)), _
  rw [ae_map_iff (measurable_graph cfg model).aemeasurable
    (by stoch_measurability)]
  filter_upwards [model.accepted_rounds,cdf_unit_ae cfg model] with x hx hu
  intro value hv
  change nativeTicket cfg (UnitUniform.index (2^256) (by positivity) (model.cdf x)) = some value at hv
  let ticket := UnitUniform.index (2^256) (by positivity) (model.cdf x)
  change Option.map Numeric.IEEESigned.native (ticketOutput cfg ticket) = some value at hv
  have hc : model.cdf x ∈ UnitUniform.cell ticket := by
    rw [← UnitUniform.preimage_cell (2^256) (by positivity)]
    exact ⟨rfl,hu⟩
  cases hi : ticketOutput cfg ticket with
  | none => simp [hi] at hv
  | some i =>
    have hv' : Numeric.IEEESigned.native i = value := by
      simpa only [hi,Option.map_some,Option.some.injEq] using hv
    exact (hx ticket hc i hi).symm.trans hv'

theorem total_event_upper (cfg : Config) (model : Model cfg) (s : Set Float) :
    (totalProgram cfg).law.toMeasure s ≤
      (model.source.measure.map (IEEEUniform.ieeeRounded .nearest)) s+ENNReal.ofReal (1/2^128) := by
  rw [total_law,Measure.map_apply (IEEEOracleMeasurable.measurable_ieeeRounded .nearest)
    (MeasurableSet.of_discrete)]
  exact (PartialRoundLaw.completed_le_target_add_failure (nativeCoupling cfg model) _
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) (nativeCoupling_sound cfg model) fallback s).trans
      (add_le_add le_rfl (native_failure_two_pow128 cfg))

theorem total_event_lower (cfg : Config) (model : Model cfg) (s : Set Float) :
    (model.source.measure.map (IEEEUniform.ieeeRounded .nearest)) s ≤
      (totalProgram cfg).law.toMeasure s+ENNReal.ofReal (1/2^128) := by
  rw [total_law,Measure.map_apply (IEEEOracleMeasurable.measurable_ieeeRounded .nearest)
    (MeasurableSet.of_discrete)]
  exact (PartialRoundLaw.target_le_completed_add_failure (nativeCoupling cfg model) _
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) (nativeCoupling_sound cfg model) fallback s).trans
      (add_le_add le_rfl (native_failure_two_pow128 cfg))

end Stochastic.BoundedIEEESampler
