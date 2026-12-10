-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Gumbel.Weights
@[expose] public section
namespace Stochastic.GumbelWeights
open scoped ENNReal

def fromStoredSource {n : Nat} (target draft : Vector Float (n+1)) (fuel : Nat)
    (readBytes : USize → IO ByteArray) : IO (Option (Speculative.Outcome (n+1)) × Nat) := do
  match prepare draft with
  | .error reason => throw (IO.userError reason)
  | .ok profile =>
    match Speculative.prepareFloat target draft fuel with
    | none => throw (IO.userError "Invalid target weights or speculative correction fuel")
    | some plan => plan.toPlan.gumbelFromWholeSource profile.preparedScores readBytes

def fromStoredSystem {n : Nat} (target draft : Vector Float (n+1)) (fuel : Nat) :
    IO (Option (Speculative.Outcome (n+1)) × Nat) :=
  fromStoredSource target draft fuel IO.getRandomBytes

noncomputable def Profile.sourceLaw {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights)
    (source : PMF (EntropyVector.Bytes (n+1+plan.toPlan.words))) :
    PMF (Option (Speculative.Outcome (n+1)) × Nat) :=
  source.map (fun bytes => plan.toPlan.runGumbelWords profile.preparedScores
    (EntropyVector.wordEquiv (n+1+plan.toPlan.words) bytes))

theorem Profile.uniform_source_law {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) :
    profile.sourceLaw plan (EntropyVector.byteProgram (n+1+plan.toPlan.words)).law=
      (plan.toPlan.gumbelSequential profile.preparedScores).law := by
  have h := congrArg (fun p => p.map (plan.toPlan.runGumbelWords profile.preparedScores))
    (EntropyVector.uniform_seed_law (n+1+plan.toPlan.words))
  rw [PMF.map_comp] at h
  exact h.trans (plan.toPlan.runGumbelWords_law profile.preparedScores)

end Stochastic.GumbelWeights
