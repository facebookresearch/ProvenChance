-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.FiniteIIDPMF
public import Stochastic.MCMC.CFTP.CachedLaw
public import Mathlib.Probability.ProductMeasure
@[expose] public section

namespace Stochastic.CFTP.ChoiceStream
open MeasureTheory

noncomputable def measure {L : Nat} (choices : PMF (Fin L)) : Measure (Nat → Fin L) :=
  Measure.infinitePi (fun _ : Nat => choices.toMeasure)

instance {L : Nat} (choices : PMF (Fin L)) : IsProbabilityMeasure (measure choices) := by
  unfold measure
  infer_instance

def take {L : Nat} (n : Nat) (bits : Nat → Fin L) : Fin n → Fin L := fun i => bits i.val

theorem measurable_prefix {L : Nat} (n : Nat) : Measurable (take (L := L) n) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

def rangeEquiv (n : Nat) : Fin n ≃ (Finset.range n) :=
  Fin.equivSubtype.trans (Equiv.subtypeEquivRight (fun i => by simp only [Finset.mem_range]))

theorem rangeEquiv_value (n : Nat) (i : Fin n) : (rangeEquiv n i).val = i.val := rfl

/-- Every finite take of the constructed infinite categorical source has
exactly the same joint law as the independent finite categorical tuple. -/
theorem prefix_law {L : Nat} (choices : PMF (Fin L)) (n : Nat) :
    (measure choices).map (take n) = (FiniteIID.pmf choices n).toMeasure := by
  let I := Finset.range n
  let e := rangeEquiv n
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Fin L) e.symm
  have hc : take n = g ∘ I.restrict := by
    funext bits i
    change bits i.val = bits (e i).val
    rfl
  have hI : Measurable (I.restrict : (Nat → Fin L) → (I → Fin L)) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  rw [hc,← Measure.map_map g.measurable hI]
  unfold measure
  rw [Measure.infinitePi_map_restrict,FiniteIID.law_pmf_toMeasure]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n => choices.toMeasure) e.symm).map_eq

end Stochastic.CFTP.ChoiceStream

namespace Stochastic.CFTP

def composePrefix {N L : Nat} (images : Fin L → StateMap N) :
    (n : Nat) → (Fin n → Fin L) → StateMap N
  | 0,_ => StateMap.identity N
  | n+1,choices => (images (choices 0)).prepend (composePrefix images n (Fin.tail choices))

theorem composePrefix_law {N L : Nat} (images : Fin L → StateMap N)
    (choices : PMF (Fin L)) (n : Nat) :
    (FiniteIID.pmf choices n).map (composePrefix images n) = mapLaw (choices.map images) n := by
  induction n with
  | zero => rw [FiniteIID.pmf,mapLaw,PMF.pure_map]; rfl
  | succ n ih =>
    rw [FiniteIID.pmf,PMF.map_bind,mapLaw,PMF.bind_map]
    apply congrArg choices.bind
    funext choice
    rw [← ih]
    dsimp only [Function.comp_def]
    rw [PMF.map_comp,PMF.map_comp]
    apply congrArg (FiniteIID.pmf choices n).map
    funext rest
    simp only [Function.comp_def,composePrefix,Fin.cons_zero,Fin.tail_cons]

end Stochastic.CFTP
