-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.BitChoices
public import Stochastic.MCMC.CFTP.OptionalStream
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory

def present {L : Nat} (source : Nat → Fin L) : Nat → Option (Fin L) := fun n => some (source n)

theorem measurable_present {L : Nat} : Measurable (present (L := L)) :=
  Measurable.of_eval (fun n => (measurable_of_countable some).comp (measurable_pi_apply n))

theorem present_source_law {L : Nat} (choices : PMF (Fin L)) :
    (ChoiceStream.measure choices).map present=
      Measure.infinitePi (fun _ : Nat => (choices.map some).toMeasure) := by
  unfold ChoiceStream.measure present
  rw [Measure.infinitePi_map_pi (fun _ : Nat => choices.toMeasure) (fun _ => measurable_of_countable some)]
  simp_rw [PMF.toMeasure_map some choices (measurable_of_countable some)]

/-- The countable optional-DDG sequence, with divergence retained, is the
source of this exact stationary-law theorem. No conditioning is used. -/
theorem Kernel.bitOutcome_stationary_law {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (positive : 0 < N)
    (stationary : StationaryCertificate kernel initial) (coalescence : kernel.failureMass positive < 1) :
    FairBitStream.measure.map (fun bits =>
      OptionalStream.output positive kernel.image (BitChoices.observations kernel.choices bits))=
      (initial.pmf.map some).toMeasure := by
  change FairBitStream.measure.map ((OptionalStream.output positive kernel.image) ∘
    (BitChoices.observations kernel.choices))=_
  rw [← Measure.map_map (OptionalStream.measurable_output positive kernel.image)
    (BitChoices.measurable_observations kernel.choices),BitChoices.observations_law,
    ← present_source_law,Measure.map_map (OptionalStream.measurable_output positive kernel.image) measurable_present]
  have he : OptionalStream.output positive kernel.image ∘ present=outcome positive kernel.image := by
    funext source
    exact OptionalStream.output_of_some positive kernel.image source
  rw [he]
  exact kernel.outcome_stationary_law initial positive stationary coalescence

end Stochastic.CFTP
