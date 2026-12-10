-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.BitStoppingPosition
public import Stochastic.MCMC.CFTP.UnboundedBitLaw
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

/-- Cost is the actual source position returned by the unbounded bit loop.
Divergence remains infinite rather than receiving a finite sentinel. -/
noncomputable def executedUnboundedBitCost {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool) : ENNReal :=
  match runUnboundedBits positive (BitChoices.prepared mass) images (BitProgram.streamBit bits) 0 with
  | none => ∞
  | some result => result.2

theorem Plan.unbounded_bits_terminate {N L : Nat} (plan : Plan N L) :
    ∀ᵐ bits ∂FairBitStream.measure, unboundedBitOutput plan.positive plan.kernel.choices plan.kernel.image bits≠none := by
  rw [ae_iff]
  change FairBitStream.measure {bits | ¬unboundedBitOutput plan.positive plan.kernel.choices plan.kernel.image bits≠none}=0
  simp only [not_not]
  exact (Measure.map_apply_of_aemeasurable
    (unboundedBitOutput_aemeasurable plan.positive plan.kernel.choices plan.kernel.image)
    (measurableSet_singleton none)).symm.trans
    ((congrArg (fun measure : Measure (Option (Fin N)) => measure {none}) plan.unbounded_law).trans
      (by simp [PMF.map_apply]))

/-- Almost-sure equality connects the stopped cost series to the cost of the
actual unbounded loop; this includes kernels with zero-bit categorical draws. -/
theorem Plan.executedUnboundedBitCost_eq {N L : Nat} (plan : Plan N L) :
    executedUnboundedBitCost plan.positive plan.kernel.choices plan.kernel.image=ᵐ[FairBitStream.measure]
      stoppedBitCost plan.positive plan.kernel.choices plan.kernel.image := by
  filter_upwards [BitChoices.all_observations_terminate plan.kernel.choices,plan.unbounded_bits_terminate]
    with bits draws stops
  cases hc : unboundedBitOutput plan.positive plan.kernel.choices plan.kernel.image bits with
  | none => exact False.elim (stops hc)
  | some value =>
    have output := (unboundedBitOutput_some_iff plan.positive plan.kernel.choices plan.kernel.image bits draws value).mp hc
    obtain ⟨position,accepted⟩ := (outcome_iff_unboundedMaps plan.positive plan.kernel.image
      (verifiedChoices plan.kernel.choices bits draws) value).mp output
    rw [executedUnboundedBitCost,unboundedBits_of_map_execution plan.positive plan.kernel.choices
      plan.kernel.image bits draws value position accepted]
    exact (stoppedBitCost_of_map_execution plan.positive plan.kernel.choices plan.kernel.image
      bits draws value position accepted).symm

/-- The executed unbounded sampler has the Wald cost formula derived from the
actual regenerative DDG draws and its history-dependent stopping rule. -/
theorem Plan.executedUnboundedBitCost_expectation {N L : Nat} (plan : Plan N L) :
    (∫⁻ bits, executedUnboundedBitCost plan.positive plan.kernel.choices plan.kernel.image bits
      ∂FairBitStream.measure)=
      (∑' n, outputLaw plan.positive plan.kernel.mapPMF n none)*
        ∫⁻ bits, (BitChoices.prepared plan.kernel.choices).streamCost bits ∂FairBitStream.measure := by
  rw [lintegral_congr_ae plan.executedUnboundedBitCost_eq]
  exact stoppedBitCost_expectation plan.positive plan.kernel.choices plan.kernel.image

theorem Plan.executedUnboundedBitCost_bound {N L : Nat} (plan : Plan N L) :
    (∫⁻ bits, executedUnboundedBitCost plan.positive plan.kernel.choices plan.kernel.image bits
      ∂FairBitStream.measure)≤
      (1-noncoalescence plan.positive plan.kernel.mapPMF)⁻¹*
        ∫⁻ bits, (BitChoices.prepared plan.kernel.choices).streamCost bits ∂FairBitStream.measure := by
  rw [lintegral_congr_ae plan.executedUnboundedBitCost_eq]
  exact stoppedBitCost_geometric_bound plan.positive plan.kernel.choices plan.kernel.image

/-- All accepted plans have finite expected actual bit cost, rather than a
cost theorem requiring an assumed integrability condition. -/
theorem Plan.executedUnboundedBitCost_finite {N L : Nat} (plan : Plan N L) :
    (∫⁻ bits, executedUnboundedBitCost plan.positive plan.kernel.choices plan.kernel.image bits
      ∂FairBitStream.measure)<∞ := by
  have coalescence : noncoalescence plan.positive plan.kernel.mapPMF<1 := by
    rw [plan.kernel.noncoalescence_exact]
    exact ENNReal.ofReal_lt_one.mpr (by exact_mod_cast plan.coalescence)
  apply plan.executedUnboundedBitCost_bound.trans_lt
  apply ENNReal.mul_lt_top
  · apply lt_top_iff_ne_top.mpr
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt coalescence))
  · exact (BitChoices.prepared plan.kernel.choices).streamCost_finite_expectation

end Stochastic.CFTP
