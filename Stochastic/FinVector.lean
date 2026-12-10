-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Stochastic.FinVector

universe u

/-- Native cons lookup uses direct index case analysis. Lean 4.36's logical
`Fin.cons` goes through `Fin.induction`; evaluating the unused recursive branch
can make lookup in a nested functional vector exponential. -/
def cons {n : Nat} {α : Fin (n+1) → Sort u}
    (head : α 0) (tail : (i : Fin n) → α i.succ) : (i : Fin (n+1)) → α i
  | ⟨0, _⟩ => head
  | ⟨j+1, hj⟩ => tail ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- A checked compiler simplification preserves the logical `Fin.cons` term,
including the already frozen program definitions, while giving native programs
the direct lookup implementation. -/
@[csimp] theorem fin_cons_eq_cons : @Fin.cons = @cons := by
  funext n α head tail i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

end Stochastic.FinVector
