-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.PartialCDFGated
@[expose] public section
namespace Stochastic.PartialCDFSearch
open MeasureTheory Set
open scoped ENNReal

def gatedImplementation (cells fuel : Nat) (hpositive : 0 < cells) (N : Nat) (hN : 0 < N)
    (bounds : Nat → RawBounds) (tail : ℚ) : Program (Option (Fin cells)) :=
  (Program.uniform N hN).map (gatedOutput cells fuel hpositive bounds tail)

theorem gatedImplementation_law (cells fuel : Nat) (hpositive : 0 < cells)
    (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds) (tail : ℚ) :
    (gatedImplementation cells fuel hpositive N hN bounds tail).law.toMeasure =
      Probability.uniformUnit.measure.map
        (fun u => gatedOutput cells fuel hpositive bounds tail (UnitUniform.index N hN u)) := by
  rw [gatedImplementation,Program.law_map,Program.law_uniform,
    ← PMF.toMeasure_map _ _ (Measurable.of_discrete),← UnitUniform.index_law N hN,
    Measure.map_map (Measurable.of_discrete) (UnitUniform.measurable_index N hN)]
  rfl

noncomputable def gatedCoupling {cells : Nat} (partition : Partition cells) (fuel N : Nat)
    (hN : 0 < N) (bounds : Nat → RawBounds) (tail : ℚ) :
    Coupling Probability.uniformUnit
      (Probability.ofProgram (gatedImplementation cells fuel partition.positive N hN bounds tail)) where
  joint := Probability.uniformUnit.map
    (fun u => (u,gatedOutput cells fuel partition.positive bounds tail (UnitUniform.index N hN u)))
    (measurable_id.prodMk ((Measurable.of_discrete
      (f := gatedOutput cells fuel partition.positive bounds tail)).comp
        (UnitUniform.measurable_index N hN)))
  fst := by
    rw [Probability.map_measure,Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  snd := by
    rw [Probability.map_measure,Measure.map_map measurable_snd (by fun_prop)]
    exact (gatedImplementation_law cells fuel partition.positive N hN bounds tail).symm

theorem gatedCoupling_sound {cells : Nat} (partition : Partition cells) (fuel : Nat)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hsound : ∀ j, ((bounds j).lower : ℝ) ≤ partition.cut j ∧
      partition.cut j ≤ ((bounds j).upper : ℝ)) (tail : ℚ) :
    ∀ᵐ xy ∂(gatedCoupling partition fuel N hN bounds tail).joint.measure,
      ∀ i, xy.2 = some i → partition.ideal fuel xy.1 = i := by
  change ∀ᵐ xy ∂Probability.uniformUnit.measure.map
    (fun u => (u,gatedOutput cells fuel partition.positive bounds tail (UnitUniform.index N hN u))), _
  rw [ae_map_iff (by fun_prop) (by stoch_measurability)]
  apply (ae_restrict_mem measurableSet_Ico).mono
  intro u hu i hi
  have hc : u ∈ UnitUniform.cell (UnitUniform.index N hN u) := by
    rw [← UnitUniform.preimage_cell N hN]
    exact ⟨rfl,hu⟩
  have he := gated_output_sound cells fuel partition.positive bounds tail _ i hi
  rw [partition.ideal_eq_index fuel u hu]
  exact (accepted_eq_index partition fuel hbits bounds hsound _ u hc i he).symm

theorem gated_accepted_dominated {cells : Nat} (partition : Partition cells) (fuel : Nat)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hsound : ∀ j, ((bounds j).lower : ℝ) ≤ partition.cut j ∧
      partition.cut j ≤ ((bounds j).upper : ℝ)) (tail : ℚ) (s : Set (Fin cells)) :
    (gatedImplementation cells fuel partition.positive N hN bounds tail).law.toMeasure
      (PartialRoundLaw.accepted s) ≤
      Probability.uniformUnit.measure (partition.ideal fuel ⁻¹' s) := by
  exact PartialRoundLaw.accepted_dominated (gatedCoupling partition fuel N hN bounds tail)
    (partition.ideal fuel) (partition.measurable_ideal fuel)
    (gatedCoupling_sound partition fuel hbits N hN bounds hsound tail) s

theorem gated_target_le_accepted_add_failure {cells : Nat} (partition : Partition cells) (fuel : Nat)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hsound : ∀ j, ((bounds j).lower : ℝ) ≤ partition.cut j ∧
      partition.cut j ≤ ((bounds j).upper : ℝ)) (tail : ℚ) (s : Set (Fin cells)) :
    Probability.uniformUnit.measure (partition.ideal fuel ⁻¹' s) ≤
      (gatedImplementation cells fuel partition.positive N hN bounds tail).law.toMeasure
        (PartialRoundLaw.accepted s)+
      (gatedImplementation cells fuel partition.positive N hN bounds tail).law.toMeasure {none} := by
  exact PartialRoundLaw.target_le_accepted_add_failure (gatedCoupling partition fuel N hN bounds tail)
    (partition.ideal fuel) (partition.measurable_ideal fuel)
    (gatedCoupling_sound partition fuel hbits N hN bounds hsound tail) s

theorem gatedImplementation_failure_bound (cells fuel : Nat) (hpositive : 0 < cells)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hzero : (bounds 0).upper = 0) (hend : (bounds cells).lower = 1) (tail epsilon : ℚ)
    (hwidth : ∀ j, j < cells → tail < (bounds j).upper → (bounds j).lower < 1-tail →
      (bounds j).upper-(bounds j).lower ≤ epsilon) :
    (gatedImplementation cells fuel hpositive N hN bounds tail).law.toMeasure {none} ≤
      2*ENNReal.ofReal ((tail : ℝ)+(N : ℝ)⁻¹)+
        cells*ENNReal.ofReal ((epsilon : ℝ)+2*(N : ℝ)⁻¹) := by
  rw [gatedImplementation_law,Measure.map_apply (by fun_prop) (MeasurableSet.singleton none)]
  change (volume.restrict (Ico (0 : ℝ) 1))
    {u : ℝ | gatedOutput cells fuel hpositive bounds tail (UnitUniform.index N hN u) = none} ≤ _
  rw [Measure.restrict_apply (by stoch_measurability)]
  have he : {u : ℝ | gatedOutput cells fuel hpositive bounds tail (UnitUniform.index N hN u) = none} ∩
      Ico 0 1 = {u : ℝ | u ∈ Ico 0 1 ∧
        gatedOutput cells fuel hpositive bounds tail (UnitUniform.index N hN u) = none} := by
    ext u
    exact and_comm
  rw [he]
  exact gated_failure_measure_bound cells fuel hpositive hbits N hN bounds hzero hend
    tail epsilon hwidth

end Stochastic.PartialCDFSearch
