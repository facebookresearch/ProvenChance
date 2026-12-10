-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.ChoiceStream
@[expose] public section

namespace Stochastic.CFTP
open MeasureTheory

/-- Extend a cached prefix by its oldest map, preserving every previous map. -/
theorem composePrefix_snoc {N L : Nat} (images : Fin L → StateMap N)
    (n : Nat) (choices : Fin (n+1) → Fin L) :
    composePrefix images (n+1) choices =
      (composePrefix images n (fun i => choices i.castSucc)).prepend (images (choices (Fin.last n))) := by
  induction n with
  | zero =>
    simp only [composePrefix,StateMap.prepend_identity,StateMap.identity_prepend]
    rfl
  | succ n ih =>
    change (images (choices 0)).prepend (composePrefix images (n+1) (Fin.tail choices)) =
      ((images (choices 0)).prepend (composePrefix images n
        (Fin.tail (fun i : Fin (n+1) => choices i.castSucc)))).prepend (images (choices (Fin.last (n+1))))
    rw [ih,StateMap.prepend_associative]
    rfl

def finiteOutput {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (n : Nat) (choices : Fin n → Fin L) : Option (Fin N) :=
  if n = 0 then none else (composePrefix images n choices).collapse positive

def prefixOutput {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (n : Nat) (source : Nat → Fin L) : Option (Fin N) :=
  finiteOutput positive images n (ChoiceStream.take n source)

theorem finiteOutput_law {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (choices : PMF (Fin L)) (n : Nat) :
    (FiniteIID.pmf choices n).map (finiteOutput positive images n) = outputLaw positive (choices.map images) n := by
  cases n with
  | zero =>
    change (FiniteIID.pmf choices 0).map (Function.const _ none) = PMF.pure none
    exact PMF.map_const _ _
  | succ n =>
    rw [outputLaw,ite_eq_right (Nat.succ_ne_zero n),← composePrefix_law images choices (n+1),PMF.map_comp]
    rfl

theorem measurable_prefixOutput {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (n : Nat) : Measurable (prefixOutput positive images n) :=
  (measurable_of_finite (finiteOutput positive images n)).comp (ChoiceStream.measurable_prefix n)

theorem prefixOutput_law {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (choices : PMF (Fin L)) (n : Nat) :
    (ChoiceStream.measure choices).map (prefixOutput positive images n) =
      (outputLaw positive (choices.map images) n).toMeasure := by
  change (ChoiceStream.measure choices).map (finiteOutput positive images n ∘ ChoiceStream.take n) = _
  rw [← Measure.map_map (measurable_of_finite _) (ChoiceStream.measurable_prefix n),ChoiceStream.prefix_law,
    PMF.toMeasure_map _ _ (measurable_of_finite _),finiteOutput_law]

theorem prefixOutput_some_refines {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) (n : Nat) (output : Fin N)
    (accepted : prefixOutput positive images n source = some output) :
    prefixOutput positive images (n+1) source = some output := by
  cases n with
  | zero => cases accepted
  | succ n =>
    change (composePrefix images (n+1) (ChoiceStream.take (n+1) source)).collapse positive = some output at accepted
    change (composePrefix images (n+2) (ChoiceStream.take (n+2) source)).collapse positive = some output
    rw [composePrefix_snoc]
    exact StateMap.coalescence_preserved positive _ _ output accepted

theorem prefixOutput_some_refines_le {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) (output : Fin N)
    {n bigger : Nat} (order : n ≤ bigger) (accepted : prefixOutput positive images n source = some output) :
    prefixOutput positive images bigger source = some output := by
  induction bigger,order using Nat.le_induction with
  | base => exact accepted
  | succ bigger _ ih => exact prefixOutput_some_refines positive images source bigger output ih

end Stochastic.CFTP
