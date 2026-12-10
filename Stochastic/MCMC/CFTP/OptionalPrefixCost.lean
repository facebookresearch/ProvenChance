-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.BitOutcomeLaw
public import Stochastic.MCMC.CFTP.ExecutedMapCost
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

def composeOptional {N L : Nat} (images : Fin L → StateMap N) :
    (n : Nat) → (Fin n → Option (Fin L)) → Option (StateMap N)
  | 0,_ => some (StateMap.identity N)
  | n+1,source => (source 0).bind (fun choice =>
      (composeOptional images n (Fin.tail source)).map (fun older => (images choice).prepend older))

theorem composeOptional_present {N L : Nat} (images : Fin L → StateMap N)
    (n : Nat) (source : Fin n → Fin L) :
    composeOptional images n (fun i => some (source i))=some (composePrefix images n source) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [composeOptional,Option.bind_some]
    change (composeOptional images n (fun i => some ((Fin.tail source) i))).map _ = _
    rw [ih,Option.map_some]
    rfl

def optionalFiniteOutput {N L : Nat} (positive : 0<N) (images : Fin L → StateMap N)
    (n : Nat) (source : Fin n → Option (Fin L)) : Option (Fin N) :=
  if n=0 then none else (composeOptional images n source).bind (fun map => map.collapse positive)

theorem optionalFiniteOutput_present {N L : Nat} (positive : 0<N) (images : Fin L → StateMap N)
    (n : Nat) (source : Fin n → Fin L) :
    optionalFiniteOutput positive images n (fun i => some (source i))=finiteOutput positive images n source := by
  unfold optionalFiniteOutput finiteOutput
  rw [composeOptional_present]
  split_ifs <;> rfl

def optionalSurvival {N L : Nat} (positive : 0<N) (images : Fin L → StateMap N)
    (n : Nat) (source : Fin n → Option (Fin L)) : ENNReal :=
  if optionalFiniteOutput positive images n source=none then 1 else 0

def takeOptional {L : Nat} (n : Nat) (source : Nat → Option (Fin L)) : Fin n → Option (Fin L) :=
  fun i => source i.val

theorem measurable_takeOptional {L : Nat} (n : Nat) : Measurable (takeOptional (L := L) n) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

theorem optionalSurvival_present {N L : Nat} (positive : 0<N) (images : Fin L → StateMap N)
    (n : Nat) (source : Nat → Fin L) :
    optionalSurvival positive images n (takeOptional n (present source))=mapCharge positive images n source := by
  unfold optionalSurvival takeOptional present
  rw [optionalFiniteOutput_present]
  unfold mapCharge
  simp only [Set.indicator_apply,Set.mem_ofPred_eq]
  rfl

/-- The survival probability of an actual regenerative DDG prefix is the
exact categorical CFTP failure mass. Divergence remains an explicit outcome. -/
theorem optionalSurvival_expectation {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (n : Nat) :
    (∫⁻ bits, optionalSurvival positive images n (takeOptional n (BitChoices.observations mass bits))
      ∂FairBitStream.measure)=outputLaw positive (mass.pmf.map images) n none := by
  let weight := optionalSurvival positive images n ∘ takeOptional n
  have measurableWeight : Measurable weight :=
    (measurable_of_countable (optionalSurvival positive images n)).comp (measurable_takeOptional n)
  change (∫⁻ bits, weight (BitChoices.observations mass bits) ∂FairBitStream.measure)=_
  rw [← lintegral_map measurableWeight (BitChoices.measurable_observations mass),
    BitChoices.observations_law,← present_source_law,
    lintegral_map measurableWeight measurable_present]
  change (∫⁻ source, optionalSurvival positive images n (takeOptional n (present source))
    ∂ChoiceStream.measure mass.pmf)=_
  simp_rw [optionalSurvival_present]
  exact (lintegral_indicator_one (μ := ChoiceStream.measure mass.pmf)
    (measurableSet_prefix positive images n none)).trans (prefix_atom positive images mass.pmf n none)

end Stochastic.CFTP
