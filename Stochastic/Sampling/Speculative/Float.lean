-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.BitProgram
public import Stochastic.Sampling.CategoricalFloat
@[expose] public section

namespace Stochastic.Speculative
open scoped BigOperators

/-- Resource checks precede Float decoding, rational normalization and entropy
reads. Zero weights are admitted; each distribution needs positive total. -/
structure Plan (M : Nat) where
  pair : Pair M
  size_positive : 0 < M
  size_limit : M ≤ 150000
  fuel : Nat
  fuel_limit : fuel ≤ 4096

structure FloatPlan {M : Nat} (target draft : Vector Float M) extends Plan M where
  targetDecoded : CategoricalDigits.FloatWeights target
  draftDecoded : CategoricalDigits.FloatWeights draft
  decodedPair : pair = ⟨Mass.ofRational targetDecoded.rational,Mass.ofRational draftDecoded.rational⟩

def prepareFloat {M : Nat} (target draft : Vector Float M) (fuel : Nat) : Option (FloatPlan target draft) :=
  if h : 0 < M ∧ M ≤ 150000 ∧ fuel ≤ 4096 then
    match CategoricalDigits.FloatWeights.prepare target,CategoricalDigits.FloatWeights.prepare draft with
    | some p,some q =>
      let pair : Pair M := ⟨Mass.ofRational p.rational,Mass.ofRational q.rational⟩
      some ⟨⟨pair,h.1,h.2.1,fuel,h.2.2⟩,p,q,rfl⟩
    | _,_ => none
  else none

def Plan.fromSource {M : Nat} (plan : Plan M) (reader : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO (((Option (Outcome M) × Nat) × BitProgram.Buffer)) :=
  plan.pair.fromSource plan.fuel reader buffer

/-- This entry point corrects an already generated draft token, retaining all
source failures and the caller's actual buffered bit position. -/
def Plan.correctFromSource {M : Nat} (plan : Plan M) (draft : Fin M) (reader : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO (((Option (Outcome M) × Nat) × BitProgram.Buffer)) :=
  BitProgram.executeFromSource (plan.pair.correction draft plan.fuel) reader buffer

def floatFromSource {M : Nat} (target draft : Vector Float M) (fuel : Nat) (reader : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO (Option (((Option (Outcome M) × Nat) × BitProgram.Buffer))) := do
  match prepareFloat target draft fuel with
  | none => return none
  | some plan => return some (← plan.toPlan.fromSource reader buffer)

/-- The target mass is the normalized exact rational behind the stored Float
weights, including subnormals and totals that overflow Float addition. -/
theorem FloatPlan.target_mass {M : Nat} {target draft : Vector Float M}
    (plan : FloatPlan target draft) (i : Fin M) :
    (plan.pair.target.values[i.val]:ℝ) = Numeric.IEEE.real target[i.val]/
      (∑ j : Fin M, Numeric.IEEE.real target[j.val]) := by
  rw [plan.decodedPair]
  simp only [Mass.ofRational_value,Rat.cast_div,Rat.cast_sum]
  simp_rw [plan.targetDecoded.real_value]

theorem FloatPlan.draft_mass {M : Nat} {target draft : Vector Float M}
    (plan : FloatPlan target draft) (i : Fin M) :
    (plan.pair.draft.values[i.val]:ℝ) = Numeric.IEEE.real draft[i.val]/
      (∑ j : Fin M, Numeric.IEEE.real draft[j.val]) := by
  rw [plan.decodedPair]
  simp only [Mass.ofRational_value,Rat.cast_div,Rat.cast_sum]
  simp_rw [plan.draftDecoded.real_value]

end Stochastic.Speculative
