-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BitExecution
public import Stochastic.Sampling.FairBitStream

@[expose] public section
namespace Stochastic.BitProgram
variable {α : Type}

/-- A deterministic stream interpretation of the same monadic bit-reading code. -/
def streamBit (bits : Nat → Bool) : StateT Nat Option Bool := fun position =>
  some (bits position,position+1)

/-- The written interpreter observes exactly the consumed prefix, and the
source state advances by the actual query count rather than the budget. -/
theorem interpret_stream {n : Nat} (p : BitProgram α n) (bits : Nat → Bool) (position : Nat) :
    (interpret (streamBit bits) p) position =
      some (run p (fun i => bits (position+i.val)),
        position+(run p (fun i => bits (position+i.val))).2) := by
  induction p generalizing position with
  | pure value =>
    rw [interpret]
    rfl
  | @draw n next ih =>
    rw [interpret]
    change ((interpret (streamBit bits) (next (bits position))) (position+1)).bind
      (fun (result,finalPosition) => some (increment result,finalPosition)) = _
    rw [ih]
    rw [Option.bind_some]
    have ht : (fun i : Fin n => bits (position+1+i.val)) =
        (fun i : Fin n => bits (position+i.succ.val)) := by
      funext i
      congr 1
      simp only [Fin.val_succ]
      omega
    rw [ht]
    change some (increment (run (next (bits position)) (fun i => bits (position+i.succ.val))),
      position+1+(run (next (bits position)) (fun i => bits (position+i.succ.val))).2) =
      some (increment (run (next (bits position)) (fun i => bits (position+i.succ.val))),
        position+((run (next (bits position)) (fun i => bits (position+i.succ.val))).2+1))
    congr 2
    omega

end Stochastic.BitProgram
