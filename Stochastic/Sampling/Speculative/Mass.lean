-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalPreparation
public import Stochastic.Sampling.CategoricalFullSemantics
@[expose] public section

namespace Stochastic.Speculative
open scoped BigOperators

/-- A stored exact finite distribution. Native preparation normalizes decoded
weights once, so no Float subtraction or division determines acceptance. -/
structure Mass (M : Nat) where
  values : Vector ℚ M
  nonnegative : ∀ i : Fin M, 0 ≤ values[i.val]
  normalized : ∑ i : Fin M, values[i.val] = 1

def Mass.ofRational {M : Nat} (data : CategoricalDigits.RationalWeights M) : Mass M :=
  let total := ∑ i : Fin M, data.values[i.val]
  { values := data.values.map (fun q => q/total)
    nonnegative := fun i => by
      simp only [Vector.getElem_map]
      exact div_nonneg (data.nonnegative i) data.positive.le
    normalized := by
      simp only [Vector.getElem_map]
      rw [← Finset.sum_div]
      exact div_self data.positive.ne' }

@[simp] theorem Mass.ofRational_value {M : Nat} (data : CategoricalDigits.RationalWeights M)
    (i : Fin M) : (Mass.ofRational data).values[i.val] =
      data.values[i.val]/(∑ j : Fin M, data.values[j.val]) := by
  simp only [Mass.ofRational,Vector.getElem_map]

def Mass.rationalWeights {M : Nat} (mass : Mass M) : CategoricalDigits.RationalWeights M where
  values := mass.values
  nonnegative := mass.nonnegative
  positive := by rw [mass.normalized]; norm_num

structure Pair (M : Nat) where
  target : Mass M
  draft : Mass M

def Pair.overlap {M : Nat} (pair : Pair M) (i : Fin M) : ℚ :=
  min pair.target.values[i.val] pair.draft.values[i.val]

def Pair.targetResidual {M : Nat} (pair : Pair M) (i : Fin M) : ℚ :=
  pair.target.values[i.val]-pair.overlap i

def Pair.draftResidual {M : Nat} (pair : Pair M) (i : Fin M) : ℚ :=
  pair.draft.values[i.val]-pair.overlap i

def Pair.acceptance {M : Nat} (pair : Pair M) : ℚ := ∑ i, pair.overlap i

def Pair.residualMass {M : Nat} (pair : Pair M) : ℚ := 1-pair.acceptance

def Pair.totalVariation {M : Nat} (pair : Pair M) : ℚ :=
  (∑ i : Fin M, |pair.target.values[i.val]-pair.draft.values[i.val]|)/2

theorem Pair.overlap_nonnegative {M : Nat} (pair : Pair M) (i : Fin M) : 0 ≤ pair.overlap i :=
  le_min (pair.target.nonnegative i) (pair.draft.nonnegative i)

theorem Pair.targetResidual_nonnegative {M : Nat} (pair : Pair M) (i : Fin M) :
    0 ≤ pair.targetResidual i := sub_nonneg.mpr (min_le_left _ _)

theorem Pair.draftResidual_nonnegative {M : Nat} (pair : Pair M) (i : Fin M) :
    0 ≤ pair.draftResidual i := sub_nonneg.mpr (min_le_right _ _)

theorem Pair.residualMass_nonnegative {M : Nat} (pair : Pair M) : 0 ≤ pair.residualMass := by
  have h : pair.acceptance ≤ 1 := by
    rw [← pair.target.normalized]
    exact Finset.sum_le_sum (fun i _ => min_le_left _ _)
  exact sub_nonneg.mpr h

theorem Pair.targetResidual_sum {M : Nat} (pair : Pair M) :
    ∑ i, pair.targetResidual i = pair.residualMass := by
  simp only [Pair.targetResidual,Finset.sum_sub_distrib,pair.target.normalized]
  rfl

theorem Pair.draftResidual_sum {M : Nat} (pair : Pair M) :
    ∑ i, pair.draftResidual i = pair.residualMass := by
  simp only [Pair.draftResidual,Finset.sum_sub_distrib,pair.draft.normalized]
  rfl

theorem Pair.acceptance_eq_one_sub_tv {M : Nat} (pair : Pair M) :
    pair.acceptance = 1-pair.totalVariation := by
  have hc : ∀ i : Fin M, 2*pair.overlap i =
      pair.target.values[i.val]+pair.draft.values[i.val]-
        |pair.target.values[i.val]-pair.draft.values[i.val]| := by
    intro i
    unfold Pair.overlap
    by_cases h : pair.target.values[i.val] ≤ pair.draft.values[i.val]
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  have hs := congrArg (fun f : Fin M → ℚ => ∑ i, f i) (funext hc)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    pair.target.normalized,pair.draft.normalized] at hs
  rw [← Finset.mul_sum] at hs
  unfold Pair.acceptance Pair.totalVariation
  linarith

/-- Conditional rejection mass before division. The first slot accepts the
already generated draft token; the other slots sample its target residual. -/
def Pair.conditionalWeight {M : Nat} (pair : Pair M) (i : Fin M) (slot : Fin (M+1)) : ℚ :=
  Fin.cases (pair.overlap i*pair.residualMass)
    (fun j => pair.draftResidual i*pair.targetResidual j) slot

theorem Pair.conditionalWeight_nonnegative {M : Nat} (pair : Pair M) (i : Fin M)
    (slot : Fin (M+1)) : 0 ≤ pair.conditionalWeight i slot := by
  refine Fin.cases ?_ (fun j => ?_) slot
  · exact mul_nonneg (pair.overlap_nonnegative i) pair.residualMass_nonnegative
  · exact mul_nonneg (pair.draftResidual_nonnegative i) (pair.targetResidual_nonnegative j)

theorem Pair.conditionalWeight_sum {M : Nat} (pair : Pair M) (i : Fin M) :
    ∑ slot, pair.conditionalWeight i slot = pair.draft.values[i.val]*pair.residualMass := by
  rw [Fin.sum_univ_succ]
  simp only [Pair.conditionalWeight,Fin.cases_zero,Fin.cases_succ]
  rw [← Finset.mul_sum,pair.targetResidual_sum]
  unfold Pair.draftResidual
  ring

def Pair.conditionalWeights {M : Nat} (pair : Pair M) (i : Fin M)
    (hr : 0 < pair.residualMass) (hq : 0 < pair.draft.values[i.val]) :
    CategoricalDigits.RationalWeights (M+1) where
  values := Vector.ofFn (pair.conditionalWeight i)
  nonnegative := fun slot => by
    rw [Vector.getElem_ofFn]
    exact pair.conditionalWeight_nonnegative i slot
  positive := by
    simp only [Vector.getElem_ofFn]
    rw [pair.conditionalWeight_sum]
    exact mul_pos hq hr

@[simp] theorem Pair.conditionalWeights_value {M : Nat} (pair : Pair M) (i : Fin M)
    (hr : 0 < pair.residualMass) (hq : 0 < pair.draft.values[i.val]) (slot : Fin (M+1)) :
    (pair.conditionalWeights i hr hq).values[slot.val] = pair.conditionalWeight i slot := by
  simp only [Pair.conditionalWeights,Vector.getElem_ofFn]

end Stochastic.Speculative
