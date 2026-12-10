-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Execution
@[expose] public section
namespace Stochastic.FiniteCoupling

/-- Resource and endpoint admission precedes preparation and the first source
read. Malformed readers propagate their error and cannot create a sample. -/
def pathFromCheckedSource {N : Nat} (rows metric : Vector (Vector ℚ N) N) (rate : ℚ)
    (edges : List (RawEdge N)) (steps : Vector (Vector (List Nat) N) N)
    (fuel start finish : Nat) (reader : USize → IO ByteArray) (buffer : BitProgram.Buffer := {}) :
    IO (Option ((Option (Fin N × Fin N) × Nat) × BitProgram.Buffer)) := do
  if h : fuel≤4096 ∧ start<N ∧ finish<N then
    match PathPlan.prepareData rows metric rate edges steps with
    | none => return none
    | some plan => return some (← plan.stepFromSource fuel ⟨start,h.2.1⟩ ⟨finish,h.2.2⟩ reader buffer)
  else return none

theorem path_word_limit (fuel : Nat) (bounded : fuel≤4096) : (fuel+63)/64≤64 := by omega

end Stochastic.FiniteCoupling
