-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.Categorical
public import Stochastic.Sampling.CategoricalShift
@[expose] public section
namespace Stochastic.AdaptiveCategorical

/-- A state-dependent cached categorical draw is instantiated with the same
unbounded DDG operation used by the estimator. -/
def nativeStep {S : Type} {M : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (mass : S → Speculative.Mass M) (update : S → Fin M → S) (coin : m Bool) (state : S) : m S := do
  let result ← (CFTP.BitChoices.prepared (mass state)).runUnbounded coin
  return update state result.1

/-- Written prefix execution reuses one retained source through every
state-dependent draw. It has no per-step reseeding or independent tapes. -/
def nativePrefix {S : Type} {M : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (mass : S → Speculative.Mass M) (update : S → Fin M → S) (coin : m Bool) (initial : S) : Nat → m S
  | 0 => pure initial
  | n+1 => do
    let previous ← nativePrefix mass update coin initial n
    nativeStep mass update coin previous

theorem nativeStep_at_semantic {S : Type} {M : Nat} (mass : S → Speculative.Mass M)
    (update : S → Fin M → S) (bits : Nat → Bool) (state : S) (start : Nat)
    (choice : Fin M) (cost position : Nat)
    (accepted : (CFTP.BitChoices.prepared (mass state)).streamExecution
      (FairBitStream.suffix start bits)=some ((choice,cost),position)) :
    nativeStep mass update (BitProgram.streamBit bits) state start=some (update state choice,start+cost) := by
  unfold nativeStep
  rw [Stochastic.CFTP.stateT_bind_apply,
    CategoricalDigits.Weights.runUnbounded_semantic_at _ bits start choice cost position accepted,Option.bind_some]
  exact Stochastic.CFTP.stateT_pure_apply _ _

/-- An actual accepted stream trace determines the finite executable prefix
exactly, including its final original-source position. -/
theorem nativePrefix_of_trace {S : Type} {M : Nat} (mass : S → Speculative.Mass M)
    (update : S → Fin M → S) (bits : Nat → Bool) (states : Nat → S) (positions : Nat → Nat) (n : Nat)
    (start : positions 0=0) (trace : ∀ j<n,
      nativeStep mass update (BitProgram.streamBit bits) (states j) (positions j)=some (states (j+1),positions (j+1))) :
    nativePrefix mass update (BitProgram.streamBit bits) (states 0) n 0=some (states n,positions n) := by
  induction n with
  | zero => rw [nativePrefix,Stochastic.CFTP.stateT_pure_apply,start]
  | succ n ih =>
    rw [nativePrefix,Stochastic.CFTP.stateT_bind_apply,ih (fun j hj => trace j (by omega)),Option.bind_some]
    exact trace n (by omega)

end Stochastic.AdaptiveCategorical
