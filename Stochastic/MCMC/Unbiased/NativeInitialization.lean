-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.Presence
public import Stochastic.MCMC.Unbiased.Initialization
@[expose] public section
namespace Stochastic.FiniteCoupling.Initialization

/-- The estimator's three written initial categorical draws before its loop. -/
def nativeTriple {N : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (plan : UnbiasedPlan N) (coin : m Bool) : m (Fin N × Fin N × Fin N) := do
  let initial := plan.initial.rationalWeights.cachedNormalized
  let rows := Vector.ofFn (fun a : Fin N => (plan.stationary.chain.rows a).rationalWeights.cachedNormalized)
  let x0 ← initial.runUnbounded coin
  let y0 ← initial.runUnbounded coin
  let x1 ← (rows[x0.1.val]).runUnbounded coin
  return (x0.1,y0.1,x1.1)

/-- The native retained history is the same three draws, in reverse order. -/
theorem native_history {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (start : Nat) :
    AdaptiveCategorical.nativePrefix (mass plan) update (BitProgram.streamBit bits) [] 3 start=
      (nativeTriple plan (BitProgram.streamBit bits) start).map
        (fun (result,position) => ([result.2.2,result.2.1,result.1],position)) := by
  simp only [AdaptiveCategorical.nativePrefix,AdaptiveCategorical.nativeStep,nativeTriple,mass,update,
    CFTP.BitChoices.prepared,Stochastic.CFTP.stateT_bind_apply,Stochastic.CFTP.stateT_pure_apply,
    Option.bind_assoc,Option.bind_some,Option.map_eq_bind,Function.comp_def,Vector.getElem_ofFn]


/-- A successful three-draw semantic history certifies the native triple and
its exact consumed bit position, deriving termination of all three calls. -/
theorem nativeTriple_of_history {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (x0 y0 x1 : Fin N)
    (accepted : (trajectory plan 3 bits).1=some [x1,y0,x0]) :
    nativeTriple plan (BitProgram.streamBit bits) 0=
      some ((x0,y0,x1),AdaptiveCategorical.streamPosition (mass plan) update [] bits 3) := by
  have h := AdaptiveCategorical.nativePrefix_of_success (mass plan) update [] bits 3 [x1,y0,x0] accepted
  rw [native_history] at h
  cases execution : nativeTriple plan (BitProgram.streamBit bits) 0 with
  | none => rw [execution,Option.map_none] at h; cases h
  | some result =>
    rw [execution,Option.map_eq_bind,Function.comp_def] at h
    rcases result with ⟨⟨a,b,c⟩,position⟩
    have equality := Option.some.inj h
    have he : c=x1 ∧ b=y0 ∧ a=x0 ∧ position=AdaptiveCategorical.streamPosition (mass plan) update [] bits 3 := by
      simpa only [Prod.mk.injEq,List.cons.injEq,and_true,and_assoc] using equality
    rcases he with ⟨rfl,rfl,rfl,rfl⟩
    rfl

end Stochastic.FiniteCoupling.Initialization
