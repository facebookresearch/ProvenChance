-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.BitSimulation
public import Stochastic.MCMC.CFTP.BitOutcomeLaw
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory

/-- The exact cached unbounded DDG execution is equal almost everywhere to
the optional categorical-source interpreter, with divergence retained. -/
theorem unboundedBitOutput_eq_ae {N L : Nat} (positive : 0 < N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) :
    unboundedBitOutput positive mass images=ᵐ[FairBitStream.measure]
      (fun bits => OptionalStream.output positive images (BitChoices.observations mass bits)) := by
  filter_upwards [BitChoices.all_observations_terminate mass] with bits accepted
  exact unboundedBitOutput_eq_optional positive mass images bits accepted

/-- This theorem is about the output of the actual unbounded DDG/stateful CFTP
loop. Stationarity and positive coalescence are checked on the stored kernel;
the fresh fair-bit law is constructed, and no result is conditioned on success. -/
theorem Kernel.unboundedBitOutput_stationary_law {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (positive : 0 < N)
    (stationary : StationaryCertificate kernel initial) (coalescence : kernel.failureMass positive < 1) :
    FairBitStream.measure.map (unboundedBitOutput positive kernel.choices kernel.image)=
      (initial.pmf.map some).toMeasure := by
  rw [Measure.map_congr (unboundedBitOutput_eq_ae positive kernel.choices kernel.image)]
  exact kernel.bitOutcome_stationary_law initial positive stationary coalescence

/-- Almost-sure measurability is proved for the executed loop itself. -/
theorem unboundedBitOutput_aemeasurable {N L : Nat} (positive : 0 < N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) : AEMeasurable (unboundedBitOutput positive mass images) FairBitStream.measure :=
  ((OptionalStream.measurable_output positive images).comp (BitChoices.measurable_observations mass)).aemeasurable.congr
    (unboundedBitOutput_eq_ae positive mass images).symm

/-- Every accepted preparation carries the exact execution law; the target is
validated before an unbounded reader can be entered. -/
theorem Plan.unbounded_law {N L : Nat} (plan : Plan N L) :
    FairBitStream.measure.map (unboundedBitOutput plan.positive plan.kernel.choices plan.kernel.image)=
      (plan.initial.pmf.map some).toMeasure :=
  plan.kernel.unboundedBitOutput_stationary_law plan.initial plan.positive plan.stationary plan.coalescence

end Stochastic.CFTP
