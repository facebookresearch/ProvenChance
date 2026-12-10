-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Correction
public import Stochastic.Sampling.BitBind
public import Stochastic.Sampling.CategoricalNative
@[expose] public section

namespace Stochastic.Speculative

structure Outcome (M : Nat) where
  draft : Fin M
  output : Fin M
  accepted : Bool
  deriving DecidableEq,Repr

def outcome {M : Nat} (draft : Fin M) (slot : Fin (M+1)) : Outcome M :=
  Fin.cases ⟨draft,draft,true⟩ (fun output => ⟨draft,output,false⟩) slot

@[simp] theorem outcome_output_zero {M : Nat} (draft : Fin M) :
    (outcome draft 0).output=draft := rfl

@[simp] theorem outcome_output_succ {M : Nat} (draft output : Fin M) :
    (outcome draft output.succ).output=output := rfl

theorem accepted_output {M : Nat} (draft : Fin M) (slot : Fin (M+1))
    (h : (outcome draft slot).accepted=true) : (outcome draft slot).output=draft := by
  revert h
  refine Fin.cases ?_ (fun output => ?_) slot
  · intro _; rfl
  · intro h
    simp only [outcome,Fin.cases_succ,reduceCtorEq] at h

def Mass.sampler {M : Nat} (mass : Mass M) (fuel : Nat) : BitProgram (Option (Fin M)) fuel :=
  mass.rationalWeights.cachedNormalized.cachedSampler fuel

/-- A checked correction samples one maximal-coupling outcome conditional on
the already generated draft token. Impossible draft tokens remain failures. -/
def Pair.correction {M : Nat} (pair : Pair M) (draft : Fin M) (fuel : Nat) :
    BitProgram (Option (Outcome M)) fuel :=
  match pair.conditionalMass draft with
  | none => .pure none
  | some mass => (mass.sampler fuel).map (fun slot => slot.map (outcome draft))

/-- The same bit program generates the draft and corrects it. Continuations
start at the actual consumed prefix; unused bits remain buffered. -/
def Pair.sampler {M : Nat} (pair : Pair M) (fuel : Nat) : BitProgram (Option (Outcome M)) (fuel+fuel) :=
  BitProgram.bind (pair.draft.sampler fuel) (fun draft =>
    match draft with
    | none => .pure none
    | some i => pair.correction i fuel)

def Pair.fromSource {M : Nat} (pair : Pair M) (fuel : Nat) (reader : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO (((Option (Outcome M) × Nat) × BitProgram.Buffer)) :=
  BitProgram.executeFromSource (pair.sampler fuel) reader buffer

/-- The executable interpreter follows the finite branching law and reports
actual consumed bits rather than its static budget. -/
theorem Pair.program_correct {M : Nat} (pair : Pair M) (fuel : Nat) :
    BitProgram.program (pair.sampler fuel) =
      (BitProgram.program (pair.draft.sampler fuel)).bind (fun draft =>
        match draft with
        | none => .pure none
        | some i => BitProgram.program (pair.correction i fuel)) := by
  rw [Pair.sampler,BitProgram.program_bind]
  congr 1
  funext draft
  cases draft <;> rfl

theorem Pair.query_bound {M : Nat} (pair : Pair M) (fuel : Nat) (bits : Fin (fuel+fuel) → Bool) :
    (BitProgram.run (pair.sampler fuel) bits).2 ≤ fuel+fuel := BitProgram.query_bound _ _

end Stochastic.Speculative
