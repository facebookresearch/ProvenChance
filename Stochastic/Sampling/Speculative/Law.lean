-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Coupling
public import Stochastic.Randomness.SparseLaw
@[expose] public section

namespace Stochastic.Speculative
open MeasureTheory
open scoped BigOperators ENNReal

def Mass.sparseLaw {M : Nat} (mass : Mass M) : SparseLaw (Fin M) where
  support := Finset.univ
  mass := fun i => mass.values[i.val]
  nonneg := mass.nonnegative
  outside := fun i hi => False.elim (hi (Finset.mem_univ i))
  sum_one := mass.normalized

noncomputable def Mass.pmf {M : Nat} (mass : Mass M) : PMF (Fin M) := mass.sparseLaw.pmf

@[simp] theorem Mass.pmf_apply {M : Nat} (mass : Mass M) (i : Fin M) :
    mass.pmf i = ENNReal.ofReal (mass.values[i.val]:ℝ) := rfl

def Mass.pure {M : Nat} (index : Fin M) : Mass M where
  values := Vector.ofFn (fun slot => if slot=index then 1 else 0)
  nonnegative := fun slot => by
    simp only [Vector.getElem_ofFn]
    split_ifs <;> norm_num
  normalized := by simp only [Vector.getElem_ofFn,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

/-- An impossible draft token is rejected explicitly. No arbitrary conditional
law is assigned to a zero-probability conditioning event. -/
def Pair.conditionalMass {M : Nat} (pair : Pair M) (i : Fin M) : Option (Mass (M+1)) :=
  if hq : 0 < pair.draft.values[i.val] then
    if hr : 0 < pair.residualMass then
      some (Mass.ofRational (pair.conditionalWeights i hr hq))
    else some (Mass.pure 0)
  else none

noncomputable def Pair.correctionPMF {M : Nat} (pair : Pair M) (i : Fin M) : PMF (Option (Fin (M+1))) :=
  match pair.conditionalMass i with
  | none => PMF.pure none
  | some mass => mass.pmf.map some


end Stochastic.Speculative
