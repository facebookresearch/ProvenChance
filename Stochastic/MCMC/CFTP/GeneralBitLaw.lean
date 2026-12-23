-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.General
public import Stochastic.MCMC.CFTP.UnboundedBitLaw
@[expose] public section

namespace Stochastic.CFTP
open MeasureTheory

/-- The cached, unbounded fair-bit interpreter has the CFTP output law under
almost-sure backward coalescence. Neither a stationary target nor a constant
single-step map is required. Divergence remains an explicit optional output. -/
theorem generalBitOutput_stationary_law {N L : Nat} (positive : 0 < N)
    (mass : Speculative.Mass L) (images : Fin L → StateMap N)
    (coalescence : AlmostSureCoalescence positive images mass.pmf) :
    FairBitStream.measure.map (unboundedBitOutput positive mass images) =
      ((coalescedLaw positive images mass.pmf coalescence).map some).toMeasure := by
  rw [Measure.map_congr (unboundedBitOutput_eq_ae positive mass images)]
  change FairBitStream.measure.map ((OptionalStream.output positive images) ∘
    (BitChoices.observations mass)) = _
  rw [← Measure.map_map (OptionalStream.measurable_output positive images)
    (BitChoices.measurable_observations mass), BitChoices.observations_law,
    ← present_source_law, Measure.map_map (OptionalStream.measurable_output positive images)
      measurable_present]
  have interpreter : OptionalStream.output positive images ∘ present =
      outcome positive images := by
    funext source
    exact OptionalStream.output_of_some positive images source
  rw [interpreter]
  exact generalOutcome_stationary_law positive images mass.pmf coalescence

/-- Stationarity is derived for the same distribution that the actual
unbounded bit execution returns; it is not a certificate supplied to the run. -/
theorem generalBitOutput_stationary {N L : Nat} (positive : 0 < N)
    (mass : Speculative.Mass L) (images : Fin L → StateMap N)
    (coalescence : AlmostSureCoalescence positive images mass.pmf) :
    Stationary (mass.pmf.map images)
      (coalescedLaw positive images mass.pmf coalescence) :=
  coalescedLaw_stationary positive images mass.pmf coalescence

end Stochastic.CFTP
