-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.StreamPosition
@[expose] public section
namespace Stochastic.AdaptiveCategorical

/-- On every successful finite adaptive history, the same native unbounded
DDG prefix returns its semantic state and exact original bit position. -/
theorem nativePrefix_of_trajectory {S : Type} {M : Nat} (mass : S → Speculative.Mass M)
    (update : S → Fin M → S) (initial : S) (bits : Nat → Bool) (n : Nat) (state : S)
    (accepted : ∀ j≤n, (streamTrajectory mass update initial j bits).1 ≠ none)
    (finalState : (streamTrajectory mass update initial n bits).1=some state) :
    nativePrefix mass update (BitProgram.streamBit bits) initial n 0=
      some (state,streamPosition mass update initial bits n) := by
  let states : Nat → S := fun j =>
    if h : j≤n then ((streamTrajectory mass update initial j bits).1).get
      (Option.isSome_iff_ne_none.mpr (accepted j h)) else initial
  have present : ∀ j≤n, some (states j)=(streamTrajectory mass update initial j bits).1 := by
    intro j hj
    dsimp only [states]
    rw [dite_eq_left hj]
    exact Option.some_get _
  have first : states 0=initial := by
    apply Option.some.inj
    rw [present 0 (Nat.zero_le n)]
    rfl
  have last : states n=state := by
    apply Option.some.inj
    rw [present n le_rfl,finalState]
  have trace : ∀ j<n,
      nativeStep mass update (BitProgram.streamBit bits) (states j) (streamPosition mass update initial bits j)=
        some (states (j+1),streamPosition mass update initial bits (j+1)) := by
    intro j hj
    exact successful_step mass update initial bits j (states j) (states (j+1))
      (present j (by omega)).symm (present (j+1) (by omega)).symm
  have h := nativePrefix_of_trace mass update bits states (streamPosition mass update initial bits) n rfl trace
  rw [first,last] at h
  exact h

end Stochastic.AdaptiveCategorical
