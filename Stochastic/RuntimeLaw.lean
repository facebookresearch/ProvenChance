-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Runtime
public import Stochastic.Law

@[expose] public section

/-! # The verified connection from seeded execution to the ideal model -/

namespace Stochastic.Program

universe u

variable {α : Type u}

/-- A successful execution always returns an outcome in the ideal law's support.
This theorem concerns reachable outcomes. It does not identify pseudo-random
execution with ideal independent randomness. -/
theorem run_supported (p : Program α) (g g' : Generator) (attempts : Nat) (value : α)
    (h : p.run g attempts = .ok (value, g')) : value ∈ p.law.support := by
  induction p generalizing g with
  | pure a =>
      simp only [run] at h
      cases h
      simp
  | draw n hn next ih =>
      rw [run] at h
      cases hs : g.sampleFin n hn attempts with
      | error e => simp [hs] at h
      | ok result =>
          rcases result with ⟨i, state⟩
          simp only [hs] at h
          rw [support_draw]
          exact Set.mem_iUnion.mpr ⟨i, ih i state h⟩

end Stochastic.Program
