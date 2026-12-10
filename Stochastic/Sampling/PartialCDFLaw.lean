-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.PartialCDFGap
@[expose] public section
namespace Stochastic.PartialCDFSearch
open MeasureTheory Set
open scoped ENNReal

theorem measurable_search_lower (probe : ℝ → Nat → Bool)
    (hm : ∀ i, MeasurableSet {u | probe u i = true})
    (fuel : Nat) (bounds : ThresholdSearch.Bounds) :
    Measurable (fun u => (ThresholdSearch.search (probe u) fuel bounds).lower) := by
  induction fuel generalizing bounds with
  | zero => simpa only [ThresholdSearch.search] using
      (measurable_const : Measurable (fun _ : ℝ => bounds.lower))
  | succ fuel ih =>
    have he : (fun u => (ThresholdSearch.search (probe u) (fuel+1) bounds).lower) =
        (fun u => if probe u ((bounds.lower+bounds.upper)/2) then
          (ThresholdSearch.search (probe u) fuel ⟨(bounds.lower+bounds.upper)/2,bounds.upper⟩).lower
        else (ThresholdSearch.search (probe u) fuel
          ⟨bounds.lower,(bounds.lower+bounds.upper)/2⟩).lower) := by
      funext u
      simp only [ThresholdSearch.search,ThresholdSearch.step]
      split <;> rfl
    rw [he]
    exact (ih _).ite (hm _) (ih _)

/-- The ideal selector is total outside [0,1) and measurable everywhere. -/
noncomputable def Partition.ideal {cells : Nat} (partition : Partition cells)
    (fuel : Nat) (u : ℝ) : Fin cells :=
  ⟨(ThresholdSearch.search (partition.probe u) fuel ⟨0,cells⟩).lower%cells,
    Nat.mod_lt _ partition.positive⟩

@[fun_prop] theorem Partition.measurable_ideal {cells : Nat} (partition : Partition cells)
    (fuel : Nat) : Measurable (partition.ideal fuel) := by
  apply (Measurable.of_discrete (f := fun n : Nat =>
    (⟨n%cells,Nat.mod_lt n partition.positive⟩ : Fin cells))).comp
  apply measurable_search_lower
  intro i
  simpa only [Partition.probe,decide_eq_true_eq] using
    (measurableSet_le measurable_const measurable_id : MeasurableSet {u : ℝ | partition.cut i ≤ u})

theorem Partition.ideal_eq_index {cells : Nat} (partition : Partition cells)
    (fuel : Nat) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
    partition.ideal fuel u = partition.index fuel u hu := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (partition.index fuel u hu).isLt

def implementation (cells fuel : Nat) (hpositive : 0 < cells) (N : Nat) (hN : 0 < N)
    (bounds : Nat → RawBounds) : Program (Option (Fin cells)) :=
  (Program.uniform N hN).map (output cells fuel hpositive bounds)

theorem implementation_law (cells fuel : Nat) (hpositive : 0 < cells) (N : Nat) (hN : 0 < N)
    (bounds : Nat → RawBounds) :
    (implementation cells fuel hpositive N hN bounds).law.toMeasure =
      Probability.uniformUnit.measure.map
        (fun u => output cells fuel hpositive bounds (UnitUniform.index N hN u)) := by
  rw [implementation,Program.law_map,Program.law_uniform,
    ← PMF.toMeasure_map _ _ (Measurable.of_discrete),← UnitUniform.index_law N hN,
    Measure.map_map (Measurable.of_discrete) (UnitUniform.measurable_index N hN)]
  rfl

noncomputable def coupling {cells : Nat} (partition : Partition cells) (fuel N : Nat)
    (hN : 0 < N) (bounds : Nat → RawBounds) :
    Coupling Probability.uniformUnit
      (Probability.ofProgram (implementation cells fuel partition.positive N hN bounds)) where
  joint := Probability.uniformUnit.map
    (fun u => (u,output cells fuel partition.positive bounds (UnitUniform.index N hN u)))
    (measurable_id.prodMk ((Measurable.of_discrete
      (f := output cells fuel partition.positive bounds)).comp (UnitUniform.measurable_index N hN)))
  fst := by
    rw [Probability.map_measure,Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  snd := by
    rw [Probability.map_measure,Measure.map_map measurable_snd (by fun_prop)]
    exact (implementation_law cells fuel partition.positive N hN bounds).symm

theorem coupling_sound {cells : Nat} (partition : Partition cells) (fuel : Nat)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hsound : ∀ j, ((bounds j).lower : ℝ) ≤ partition.cut j ∧
      partition.cut j ≤ ((bounds j).upper : ℝ)) :
    ∀ᵐ xy ∂(coupling partition fuel N hN bounds).joint.measure,
      ∀ i, xy.2 = some i → partition.ideal fuel xy.1 = i := by
  change ∀ᵐ xy ∂Probability.uniformUnit.measure.map
    (fun u => (u,output cells fuel partition.positive bounds (UnitUniform.index N hN u))), _
  rw [ae_map_iff (by fun_prop) (by stoch_measurability)]
  apply (ae_restrict_mem measurableSet_Ico).mono
  intro u hu i hi
  have hc : u ∈ UnitUniform.cell (UnitUniform.index N hN u) := by
    rw [← UnitUniform.preimage_cell N hN]
    exact ⟨rfl,hu⟩
  rw [partition.ideal_eq_index fuel u hu]
  exact (accepted_eq_index partition fuel hbits bounds hsound _ u hc i hi).symm

theorem accepted_law_dominated {cells : Nat} (partition : Partition cells) (fuel : Nat)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hsound : ∀ j, ((bounds j).lower : ℝ) ≤ partition.cut j ∧
      partition.cut j ≤ ((bounds j).upper : ℝ)) (s : Set (Fin cells)) :
    (implementation cells fuel partition.positive N hN bounds).law.toMeasure
      (PartialRoundLaw.accepted s) ≤
      Probability.uniformUnit.measure (partition.ideal fuel ⁻¹' s) := by
  exact PartialRoundLaw.accepted_dominated (coupling partition fuel N hN bounds)
    (partition.ideal fuel) (partition.measurable_ideal fuel)
    (coupling_sound partition fuel hbits N hN bounds hsound) s

theorem target_le_accepted_add_failure {cells : Nat} (partition : Partition cells) (fuel : Nat)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hsound : ∀ j, ((bounds j).lower : ℝ) ≤ partition.cut j ∧
      partition.cut j ≤ ((bounds j).upper : ℝ)) (s : Set (Fin cells)) :
    Probability.uniformUnit.measure (partition.ideal fuel ⁻¹' s) ≤
      (implementation cells fuel partition.positive N hN bounds).law.toMeasure
        (PartialRoundLaw.accepted s)+
      (implementation cells fuel partition.positive N hN bounds).law.toMeasure {none} := by
  exact PartialRoundLaw.target_le_accepted_add_failure (coupling partition fuel N hN bounds)
    (partition.ideal fuel) (partition.measurable_ideal fuel)
    (coupling_sound partition fuel hbits N hN bounds hsound) s

theorem implementation_failure_bound (cells fuel : Nat) (hpositive : 0 < cells)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hzero : (bounds 0).upper = 0) (hend : (bounds cells).lower = 1) :
    (implementation cells fuel hpositive N hN bounds).law.toMeasure {none} ≤
      ∑ j ∈ Finset.range cells,
        ENNReal.ofReal (((bounds j).upper : ℝ)-(bounds j).lower+2*(N : ℝ)⁻¹) := by
  rw [implementation_law,Measure.map_apply (by fun_prop) (MeasurableSet.singleton none)]
  change (volume.restrict (Ico (0 : ℝ) 1))
    {u : ℝ | output cells fuel hpositive bounds (UnitUniform.index N hN u) = none} ≤ _
  rw [Measure.restrict_apply (by stoch_measurability)]
  have he : {u : ℝ | output cells fuel hpositive bounds (UnitUniform.index N hN u) = none} ∩
      Ico 0 1 = {u : ℝ | u ∈ Ico 0 1 ∧
        output cells fuel hpositive bounds (UnitUniform.index N hN u) = none} := by
    ext u
    exact and_comm
  rw [he]
  exact failure_measure_bound cells fuel hpositive hbits N hN bounds hzero hend

end Stochastic.PartialCDFSearch
