-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.LaggedPosition
public import Stochastic.MCMC.Unbiased.FiniteEstimate
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory

/-- Finite meeting and proved faithful persistence certify every pair draw,
including all later semantic draws, without any default category. -/
theorem all_pairs_of_meeting {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (faithful : ∀ n, met (trajectory plan n bits).1 → met (trajectory plan (n+1) bits).1)
    (meeting : ∃ n, met (trajectory plan n bits).1) :
    ∀ j, (trajectory plan j bits).1≠none := by
  rcases meeting with ⟨n,hn⟩
  cases state : (trajectory plan n bits).1 with
  | none => rw [state] at hn; exact False.elim hn
  | some pair =>
    intro j
    by_cases earlier : j≤n
    · exact successful_prefixes plan bits n pair state j earlier
    · have later : met (trajectory plan j bits).1 := met_later plan bits faithful n j hn (by omega)
      intro failed
      rw [failed] at later
      exact later

/-- The actual nonoptional pair is extracted only from a proof that the
semantic execution succeeded. It introduces no fallback value. -/
noncomputable def retainedPair {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (accepted : ∀ j, (trajectory plan j bits).1≠none) (n : Nat) : Fin N × Fin N :=
  ((trajectory plan n bits).1).get (Option.isSome_iff_ne_none.mpr (accepted n))

theorem retainedPair_some {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (accepted : ∀ j, (trajectory plan j bits).1≠none) (n : Nat) :
    some (retainedPair plan bits accepted n)=(trajectory plan n bits).1 := Option.some_get _

end Stochastic.FiniteCoupling.LaggedTrajectory
