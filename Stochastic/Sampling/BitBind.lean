-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitEntropy

@[expose] public section

/-! Sequential fair-bit composition preserves early termination. A returned
branch starts its continuation immediately, retaining every unqueried suffix
bit. The static budgets add, while the actual cost law adds only queries used.
-/

namespace Stochastic.BitProgram

variable {α β : Type*} {n m : Nat}

theorem evaluation_pad {m : Nat} (h : n ≤ m) (p : BitProgram α n) :
    evaluation (pad h p) = evaluation p := by
  induction p generalizing m with
  | @pure n value => cases n <;> cases m <;> simp only [pad,evaluation]
  | @draw n next ih =>
    cases m with
    | zero => omega
    | succ m =>
      change (Program.coin.bind fun bit =>
        (evaluation (pad (Nat.le_of_succ_le_succ h) (next bit))).map increment) = _
      simp only [ih,evaluation]

def bind : {n : Nat} → BitProgram α n → (α → BitProgram β m) → BitProgram β (m+n)
  | n,.pure value,next => pad (by omega : m ≤ m+n) (next value)
  | _+1,.draw branches,next => .draw fun bit => bind (branches bit) next

def appendCost (cost : Nat) (result : β × Nat) : β × Nat := (result.1,result.2+cost)

/-- The complete value-and-cost law of sequential execution. Padding a pure
branch does not consume its unused budget before running the continuation. -/
theorem evaluation_bind (p : BitProgram α n) (next : α → BitProgram β m) :
    evaluation (bind p next) = (evaluation p).bind
      (fun result => (evaluation (next result.1)).map (appendCost result.2)) := by
  induction p with
  | pure value =>
    simp only [bind,evaluation_pad,evaluation,Program.pure_bind]
    exact (Program.map_id _).symm
  | draw branches ih =>
    simp only [bind,evaluation,ih,Program.map_bind,Program.bind_assoc,Program.bind_map,
      Program.map_comp,Function.comp_def,increment,appendCost,Nat.add_assoc]
    rfl

theorem program_bind (p : BitProgram α n) (next : α → BitProgram β m) :
    program (bind p next) = (program p).bind (fun value => program (next value)) := by
  simp only [program,evaluation_bind,Program.map_bind,Program.bind_map,Program.map_comp,
    Function.comp_def,appendCost]

theorem expected_queries_bind (p : BitProgram α n) (next : α → BitProgram β m) :
    (evaluation (bind p next)).expect (fun result => (result.2 : ℝ)) =
      (evaluation p).expect (fun result => (result.2 : ℝ))+
        (program p).expect (fun value => (evaluation (next value)).expect (fun result => (result.2 : ℝ))) := by
  rw [evaluation_bind,Program.expect_bind]
  simp only [Program.expect_map,appendCost,Nat.cast_add,Program.expect_add,Program.expect_const,
    program]
  ring

end Stochastic.BitProgram
