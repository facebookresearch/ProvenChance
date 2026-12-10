-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace Stochastic.Verification

/-- Testing a finite set cannot establish universal machine conformance if
an input is omitted. A conforming implementation and a disagreeing one can
produce exactly the same observations on every tested input. -/
theorem finite_testing_not_universal {α β : Type*} [DecidableEq α]
    (tests : Finset α) (specification : α → β) (unseen : α) (hu : unseen ∉ tests)
    (other : β) (ho : other ≠ specification unseen) :
    ∃ implementation : α → β,
      (∀ x ∈ tests, implementation x = specification x) ∧
        implementation unseen ≠ specification unseen := by
  refine ⟨fun x => if x = unseen then other else specification x, ?_, ?_⟩
  · intro x hx
    have hxu : x ≠ unseen := fun h => hu (h ▸ hx)
    simp only [hxu, ite_false]
  · simpa only [ite_true] using ho

end Stochastic.Verification
