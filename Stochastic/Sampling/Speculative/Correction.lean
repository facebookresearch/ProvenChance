-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Law
@[expose] public section
namespace Stochastic.Speculative
open MeasureTheory
open scoped BigOperators ENNReal

@[simp] theorem Mass.pure_value {M : Nat} (index slot : Fin M) :
    (Mass.pure index).values[slot.val] = if slot=index then 1 else 0 := by
  simp only [Mass.pure,Vector.getElem_ofFn]

def Pair.conditionalProbability {M : Nat} (pair : Pair M) (i : Fin M) (slot : Fin (M+1)) : ℚ :=
  match pair.conditionalMass i with
  | none => 0
  | some mass => mass.values[slot.val]

theorem Pair.zero_draft {M : Nat} (pair : Pair M) (i : Fin M)
    (hq : ¬0 < pair.draft.values[i.val]) :
    pair.draft.values[i.val]=0 ∧ pair.overlap i=0 ∧ pair.draftResidual i=0 := by
  have h := le_antisymm (le_of_not_gt hq) (pair.draft.nonnegative i)
  have hc : pair.overlap i=0 :=
    le_antisymm ((min_le_right _ _).trans h.le) (pair.overlap_nonnegative i)
  refine ⟨h,hc,?_⟩
  simp only [Pair.draftResidual,h,hc,sub_self]

/-- The unconditional mass of every conditional outcome is exactly the
maximal-coupling mass, including zero draft masses and equal distributions. -/
theorem Pair.conditional_joint {M : Nat} (pair : Pair M) (i : Fin M) (slot : Fin (M+1)) :
    pair.draft.values[i.val]*pair.conditionalProbability i slot =
      Fin.cases (pair.overlap i) (fun j => pair.rejectedJoint i j) slot := by
  by_cases hq : 0 < pair.draft.values[i.val]
  · by_cases hr : 0 < pair.residualMass
    · simp only [Pair.conditionalProbability,Pair.conditionalMass,dite_eq_left hq,dite_eq_left hr,
        Mass.ofRational_value,Pair.conditionalWeights_value]
      rw [pair.conditionalWeight_sum]
      refine Fin.cases ?_ (fun j => ?_) slot
      · simp only [Fin.cases_zero]
        change pair.draft.values[i.val]*(pair.overlap i*pair.residualMass/
          (pair.draft.values[i.val]*pair.residualMass))=pair.overlap i
        field_simp
      · simp only [Fin.cases_succ]
        change pair.draft.values[i.val]*(pair.draftResidual i*pair.targetResidual j/
          (pair.draft.values[i.val]*pair.residualMass))=pair.rejectedJoint i j
        unfold Pair.rejectedJoint
        field_simp
    · have hz := le_antisymm (le_of_not_gt hr) pair.residualMass_nonnegative
      simp only [Pair.conditionalProbability,Pair.conditionalMass,dite_eq_left hq,dite_eq_right hr,
        Mass.pure_value]
      refine Fin.cases ?_ (fun j => ?_) slot
      · have he := pair.draftResidual_zero hz i
        unfold Pair.draftResidual at he
        simp only [Fin.cases_zero,↓reduceIte,mul_one]
        linarith
      · have hn : j.succ ≠ (0 : Fin (M+1)) := Fin.succ_ne_zero j
        simp only [Fin.cases_succ,hn,↓reduceIte,mul_zero,Pair.rejectedJoint,hz,div_zero]
  · have hz := pair.zero_draft i hq
    rw [hz.1,zero_mul]
    refine Fin.cases ?_ (fun j => ?_) slot
    · simpa only [Fin.cases_zero] using hz.2.1.symm
    · simp only [Fin.cases_succ,Pair.rejectedJoint,hz.2.2,zero_mul,zero_div]

@[simp] theorem Mass.map_some_apply {M : Nat} (mass : Mass M) (slot : Fin M) :
    (mass.pmf.map some) (some slot) = mass.pmf slot := by
  simp [PMF.map_apply,tsum_fintype]

theorem Pair.correction_some {M : Nat} (pair : Pair M) (i : Fin M) (slot : Fin (M+1)) :
    pair.correctionPMF i (some slot) = ENNReal.ofReal (pair.conditionalProbability i slot : ℝ) := by
  unfold Pair.correctionPMF Pair.conditionalProbability
  cases h : pair.conditionalMass i with
  | none => simp only [PMF.pure_apply,reduceCtorEq,ite_false,Rat.cast_zero,ENNReal.ofReal_zero]
  | some mass => simp only [Mass.map_some_apply,Mass.pmf_apply]

end Stochastic.Speculative
