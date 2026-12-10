-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Exponential.Survival
public import Stochastic.Analysis.CDFTransport.Coordinate
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
namespace Stochastic.ExponentialRace
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

def strictWin {n : Nat} (index : Fin (n+1)) : Set (Fin (n+1) → ℝ) :=
  {times | ∀ j,j≠index → times index<times j}

theorem measurable_strictWin {n : Nat} (index : Fin (n+1)) : MeasurableSet (strictWin index) := by
  classical
  unfold strictWin
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases same : j=index
  · simp only [same,ne_eq,not_true_eq_false,false_implies,ofPred_true,MeasurableSet.univ]
  · simpa [same] using
      (measurableSet_lt
        (show Measurable (fun scores : Fin (n+1) → ℝ => scores index) from measurable_pi_apply index)
        (show Measurable (fun scores : Fin (n+1) → ℝ => scores j) from measurable_pi_apply j))

theorem insert_win {n : Nat} (index : Fin (n+1)) (head : ℝ) (tail : Fin n → ℝ) :
    index.insertNth head tail∈strictWin index ↔ ∀ j,head<tail j := by
  unfold strictWin
  change (∀ j,j≠index →
    Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) index head tail index <
      Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) index head tail j) ↔ _
  rw [index.forall_iff_succAbove]
  simp only [ne_eq,not_true_eq_false,false_implies,true_and,Fin.succAbove_ne,
    not_false_eq_true,true_implies,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem rectangle_survival (n : Nat) (rates : Fin n → ℝ) (positive : ∀ i,0<rates i) (head : ℝ) :
    (Measure.pi (fun i => expMeasure (rates i))).real {tail | ∀ i,head<tail i}=
      ∏ i,if 0≤head then Real.exp (-(rates i*head)) else 1 := by
  let probability : ∀ i,IsProbabilityMeasure (expMeasure (rates i)) := fun i => isProbabilityMeasure_expMeasure (positive i)
  have rectangle : {tail : Fin n → ℝ | ∀ i,head<tail i}=univ.pi (fun _ => Ioi head) := by
    ext tail
    simp only [mem_ofPred_eq,mem_pi,mem_univ,true_implies,mem_Ioi]
  rw [rectangle]
  unfold Measure.real
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ => survival (rates i) (positive i) head)

/-- The winning probability is obtained from the whole product measure by
Fubini, retaining every independent clock and its actual rate. -/
theorem win_integral {n : Nat} (rates : Fin (n+1) → ℝ) (positive : ∀ i,0<rates i)
    (index : Fin (n+1)) :
    (Measure.pi (fun i => expMeasure (rates i))).real (strictWin index)=
      ∫ head, ∏ j : Fin n,if 0≤head then Real.exp (-(rates (index.succAbove j)*head)) else 1
        ∂(expMeasure (rates index)) := by
  let probability : ∀ i,IsProbabilityMeasure (expMeasure (rates i)) := fun i => isProbabilityMeasure_expMeasure (positive i)
  let equivalence := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) index
  have map := ((measurePreserving_piFinSuccAbove (fun i => expMeasure (rates i)) index).symm).map_eq
  rw [← map,map_measureReal_apply equivalence.symm.measurable (measurable_strictWin index)]
  have event : equivalence.symm ⁻¹' strictWin index=
      {pair : ℝ × (Fin n → ℝ) | ∀ j,pair.1<pair.2 j} := by
    ext pair
    change index.insertNth pair.1 pair.2∈strictWin index ↔ ∀ j,pair.1<pair.2 j
    exact insert_win index pair.1 pair.2
  have paired_measurable : MeasurableSet {pair : ℝ × (Fin n → ℝ) | ∀ j,pair.1<pair.2 j} :=
    event ▸ equivalence.symm.measurable (measurable_strictWin index)
  rw [event,ProductOrderTransport.real_product _ _ _ paired_measurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun head => rectangle_survival n (fun j => rates (index.succAbove j)) (fun j => positive _) head)

end Stochastic.ExponentialRace
