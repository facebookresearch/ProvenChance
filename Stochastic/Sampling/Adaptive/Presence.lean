-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.PrefixBridge
@[expose] public section
namespace Stochastic.AdaptiveCategorical

/-- Optional adaptive execution never recovers from categorical divergence;
there is no hidden fallback state or category. -/
theorem trajectory_none_persists {S : Type} {M : Nat} (mass : S → Speculative.Mass M)
    (update : S → Fin M → S) (initial : S) (bits : Nat → Bool) (n bigger : Nat)
    (failed : (streamTrajectory mass update initial n bits).1=none) (order : n≤bigger) :
    (streamTrajectory mass update initial bigger bits).1=none := by
  apply Nat.le_induction (motive := fun j _ =>
    (streamTrajectory mass update initial j bits).1=none) failed ?_ bigger order
  intro j _ ih
  change output mass update (streamTrajectory mass update initial j bits).1
    (streamTrajectory mass update initial j bits).2=none
  rw [ih]
  rfl

/-- Successful final execution certifies every needed earlier draw rather
than assuming that an unbounded categorical call terminated. -/
theorem successful_prefixes {S : Type} {M : Nat} (mass : S → Speculative.Mass M)
    (update : S → Fin M → S) (initial : S) (bits : Nat → Bool) (n : Nat) (state : S)
    (accepted : (streamTrajectory mass update initial n bits).1=some state) :
    ∀ j≤n, (streamTrajectory mass update initial j bits).1≠none := by
  intro j hj failed
  have h := trajectory_none_persists mass update initial bits j n failed hj
  rw [accepted] at h
  cases h

/-- Every successful semantic prefix has the exact written native result and
consumed source position; all termination side conditions are derived. -/
theorem nativePrefix_of_success {S : Type} {M : Nat} (mass : S → Speculative.Mass M)
    (update : S → Fin M → S) (initial : S) (bits : Nat → Bool) (n : Nat) (state : S)
    (accepted : (streamTrajectory mass update initial n bits).1=some state) :
    nativePrefix mass update (BitProgram.streamBit bits) initial n 0=
      some (state,streamPosition mass update initial bits n) :=
  nativePrefix_of_trajectory mass update initial bits n state
    (successful_prefixes mass update initial bits n state accepted) accepted

end Stochastic.AdaptiveCategorical
