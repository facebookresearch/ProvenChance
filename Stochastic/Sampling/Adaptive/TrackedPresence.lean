-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.TrackedStream
@[expose] public section
namespace Stochastic.AdaptiveCategorical.Tracked

/-- A failed adaptive trajectory has no recovery or default state. -/
theorem none_persists {S : Type} {M : Nat} (mass : S → Speculative.Mass M)
    (update : S → Fin M → S) (initialState : (Nat → Bool) → Option S)
    (initialSource : (Nat → Bool) → (Nat → Bool)) (bits : Nat → Bool) (n bigger : Nat)
    (failed : (trajectory mass update initialState initialSource n bits).1=none) (order : n≤bigger) :
    (trajectory mass update initialState initialSource bigger bits).1=none := by
  apply Nat.le_induction (motive := fun j _ =>
    (trajectory mass update initialState initialSource j bits).1=none) failed ?_ bigger order
  intro j _ ih
  change output mass update (trajectory mass update initialState initialSource j bits).1
    (trajectory mass update initialState initialSource j bits).2=none
  rw [ih]
  rfl

/-- An accepted final state derives success of every required earlier draw. -/
theorem successful_prefixes {S : Type} {M : Nat} (mass : S → Speculative.Mass M)
    (update : S → Fin M → S) (initialState : (Nat → Bool) → Option S)
    (initialSource : (Nat → Bool) → (Nat → Bool)) (bits : Nat → Bool) (n : Nat) (state : S)
    (accepted : (trajectory mass update initialState initialSource n bits).1=some state) :
    ∀ j≤n, (trajectory mass update initialState initialSource j bits).1≠none := by
  intro j hj failed
  have h := none_persists mass update initialState initialSource bits j n failed hj
  rw [accepted] at h
  cases h

end Stochastic.AdaptiveCategorical.Tracked
