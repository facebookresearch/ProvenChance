-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.UnboundedBridge
@[expose] public section
namespace Stochastic.CFTP.OptionalStream
open MeasureTheory

/-- A failed categorical draw aborts the source interpreter explicitly. -/
def draw {N L : Nat} (images : Fin L → StateMap N) (source : Nat → Option (Fin L)) :
    StateT Nat Option (StateMap N) := fun position =>
  (source position).map (fun choice => (images choice,position+1))

def runPrefix {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Option (Fin L)) : Nat → StateMap N → Nat → Option (Option (Fin N) × Nat)
  | 0,_,position => some (none,position)
  | n+1,recent,position => (source position).bind (fun choice =>
      let next := recent.prepend (images choice)
      match next.collapse positive with
      | some output => some (some output,position+1)
      | none => runPrefix positive images source n next (position+1))

theorem draw_step {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Option (Fin L)) (recent : StateMap N) (position : Nat) :
    step (m := StateT Nat Option) positive (draw images source) recent position=
      (source position).map (fun choice =>
        ((match (recent.prepend (images choice)).collapse positive with
          | some value => Sum.inl value
          | none => Sum.inr (recent.prepend (images choice))),position+1)) := by
  unfold step
  rw [stateT_bind_apply]
  unfold draw
  cases source position with
  | none => rfl
  | some choice =>
    simp only [Option.map_some,Option.bind_some]
    cases (recent.prepend (images choice)).collapse positive with
    | none => exact stateT_pure_apply _ _
    | some value => exact stateT_pure_apply _ _

theorem prefix_interpretation {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Option (Fin L)) (n : Nat) (recent : StateMap N) (position : Nat) :
    Until.runBudget (m := StateT Nat Option) (step positive (draw images source)) n recent position =
      runPrefix positive images source n recent position := by
  induction n generalizing recent position with
  | zero => rfl
  | succ n ih =>
    rw [Until.runBudget,stateT_bind_apply,draw_step]
    cases hs : source position with
    | none => simp only [hs,Option.map_none,Option.bind_none,runPrefix]
    | some choice =>
      simp only [hs,Option.map_some,Option.bind_some,runPrefix]
      cases hc : (recent.prepend (images choice)).collapse positive with
      | none => simpa only [hc] using ih (recent.prepend (images choice)) (position+1)
      | some value => simp only [stateT_pure_apply]

def run {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Option (Fin L)) : Option (Fin N × Nat) :=
  haveI : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  Until.run (m := StateT Nat Option) (step positive (draw images source)) (StateMap.identity N) 0

def output {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Option (Fin L)) : Option (Fin N) := (run positive images source).map Prod.fst

theorem prefix_measurable {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (n : Nat) (recent : StateMap N) (position : Nat) :
    Measurable (fun source => runPrefix positive images source n recent position) := by
  induction n generalizing recent position with
  | zero => exact measurable_const
  | succ n ih =>
    let combine : Option (Fin L) × (Fin L → Option (Option (Fin N) × Nat)) → Option (Option (Fin N) × Nat) :=
      fun pair => pair.1.bind pair.2
    have branches : Measurable (fun source => fun choice : Fin L =>
        match (recent.prepend (images choice)).collapse positive with
        | some output => some (some output,position+1)
        | none => runPrefix positive images source n (recent.prepend (images choice)) (position+1)) := by
      apply Measurable.of_eval
      intro choice
      cases (recent.prepend (images choice)).collapse positive with
      | none => exact ih _ _
      | some output => exact measurable_const
    exact (measurable_of_countable combine).comp ((measurable_pi_apply position).prodMk branches)

theorem output_some_iff {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Option (Fin L)) (value : Fin N) :
    output positive images source=some value ↔
      ∃ n position, runPrefix positive images source n (StateMap.identity N) 0=some (some value,position) := by
  have : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  constructor
  · intro accepted
    obtain ⟨result,hr,hvalue⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨n,hn⟩ := Until.run_stateT_some_has_budget (step positive (draw images source)) (StateMap.identity N) 0 result hr
    rw [prefix_interpretation,hvalue] at hn
    exact ⟨n,result.2,hn⟩
  · rintro ⟨n,position,accepted⟩
    have h : run positive images source=some (value,position) :=
      Until.runBudget_stateT_some (step positive (draw images source)) n (StateMap.identity N) 0 value position
        ((prefix_interpretation positive images source n (StateMap.identity N) 0).trans accepted)
    exact congrArg (Option.map Prod.fst) h

theorem measurable_output {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N) :
    Measurable (output positive images) := by
  have atoms : ∀ value : Option (Fin N), MeasurableSet {source | output positive images source=value} := by
    intro value
    cases value with
    | some value =>
      have he : {source | output positive images source=some value} =
          ⋃ n, ⋃ position, {source | runPrefix positive images source n (StateMap.identity N) 0=some (some value,position)} := by
        ext source
        simp only [Set.mem_ofPred_eq,Set.mem_iUnion,output_some_iff]
      rw [he]
      exact MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun position =>
        (measurableSet_singleton _).preimage (prefix_measurable positive images n _ _)))
    | none =>
      have he : {source | output positive images source=none}=
          (⋃ value : Fin N, {source | output positive images source=some value})ᶜ := by
        ext source
        simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_iUnion]
        cases output positive images source <;> simp
      rw [he]
      exact (MeasurableSet.iUnion (fun value => by
        have he : {source | output positive images source=some value}=
          ⋃ n, ⋃ position, {source | runPrefix positive images source n (StateMap.identity N) 0=some (some value,position)} := by
          ext source
          simp only [Set.mem_ofPred_eq,Set.mem_iUnion,output_some_iff]
        rw [he]
        exact MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun position =>
          (measurableSet_singleton _).preimage (prefix_measurable positive images n _ _))))).compl
  intro S _
  have he : output positive images ⁻¹' S=⋃ value ∈ S, {source | output positive images source=value} := by
    ext source
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨output positive images source,h,rfl⟩
    · rintro ⟨value,h,he⟩; exact he.symm ▸ h
  rw [he]
  exact MeasurableSet.iUnion (fun value => MeasurableSet.iUnion (fun _ => atoms value))

/-- The optional-source implementation specializes to the actual categorical
runner when every provided coordinate is present. -/
theorem output_of_some {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) :
    output positive images (fun n => some (source n))=outcome positive images source := by
  have he : draw images (fun n => some (source n))=mapDraw images source := rfl
  unfold output run
  rw [he]
  exact unboundedMaps_output positive images source

end Stochastic.CFTP.OptionalStream
