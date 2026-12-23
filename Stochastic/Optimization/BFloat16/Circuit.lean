-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Optimization.BFloat16.WordSource
public import Stochastic.Randomness.WordCircuit.Reindex
@[expose] public section

namespace Stochastic.BFloat16Quadratic.Circuit
open Stochastic.WordCircuit

/-- The threshold m/128 is positive and at most 1/4. The comparison uses
only bounded integer state indices; it does not evaluate real arithmetic. -/
def failure (m : Fin 33) (state : State) : Bool :=
  decide (state.val ≤ 32 - m.val ∨ 32 + m.val ≤ state.val)

def finish {W : Nat} (m : Fin 33) : Code W 8 :=
  .step 3 (.constant (UInt64.ofNat (33 - m.val))) <|
  .step 4 (.less 0 3) <|
  .step 3 (.constant (UInt64.ofNat (32 + m.val))) <|
  .step 5 (.less 0 3) <|
  .step 6 (.constant 0) <|
  .step 5 (.equal 5 6) <|
  .step 4 (.or 4 5) <|
  .halt 4

/-- Ten actual fixed-width instructions implement one adaptive SGD step.
Registers 1 and 2 hold 2 and 64. Register 0 stores the rounded state index. -/
def stepCode {W : Nat} (i : Fin W) (next : Code W 8) : Code W 8 :=
  .step 3 (.input i) <|
  .step 4 (.mod 3 1) <|
  .step 5 (.div 3 1) <|
  .step 5 (.mod 5 1) <|
  .step 4 (.mul 4 2) <|
  .step 6 (.add 0 4) <|
  .step 7 (.mod 6 1) <|
  .step 7 (.mul 7 5) <|
  .step 0 (.div 6 1) <|
  .step 0 (.add 0 7) next

def advance (registers : Vector UInt64 8) (word : UInt64) : Vector UInt64 8 :=
  let registers := registers.set 3 word
  let registers := registers.set 4 (registers[3] % registers[1])
  let registers := registers.set 5 (registers[3] / registers[1])
  let registers := registers.set 5 (registers[5] % registers[1])
  let registers := registers.set 4 (registers[4] * registers[2])
  let registers := registers.set 6 (registers[0] + registers[4])
  let registers := registers.set 7 (registers[6] % registers[1])
  let registers := registers.set 7 (registers[7] * registers[5])
  let registers := registers.set 0 (registers[6] / registers[1])
  registers.set 0 (registers[0] + registers[7])

def finishRegisters (m : Fin 33) (registers : Vector UInt64 8) : Vector UInt64 8 :=
  let registers := registers.set 3 (UInt64.ofNat (33 - m.val))
  let registers := registers.set 4 (if registers[0] < registers[3] then 1 else 0)
  let registers := registers.set 3 (UInt64.ofNat (32 + m.val))
  let registers := registers.set 5 (if registers[0] < registers[3] then 1 else 0)
  let registers := registers.set 6 0
  let registers := registers.set 5 (if registers[5] = registers[6] then 1 else 0)
  registers.set 4 (registers[4] ||| registers[5])

theorem finishRegisters_execute {W : Nat} (m : Fin 33) (source : Fin W → UInt64)
    (registers : Vector UInt64 8) :
    (finish m).execute source registers = ((finishRegisters m registers)[4] != 0) := rfl

theorem stepCode_execute {W : Nat} (source : Fin W → UInt64) (i : Fin W)
    (next : Code W 8) (registers : Vector UInt64 8) :
    (stepCode i next).execute source registers = next.execute source (advance registers (source i)) := rfl

theorem advance_constants (registers : Vector UInt64 8) (word : UInt64) :
    (advance registers word)[1] = registers[1] ∧ (advance registers word)[2] = registers[2] := by
  simp [advance]

theorem advance_state (registers : Vector UInt64 8) (word : UInt64) (state : State)
    (stored : registers[0] = UInt64.ofNat state.val)
    (two : registers[1] = 2) (sixtyFour : registers[2] = 64) :
    (advance registers word)[0] = UInt64.ofNat (step state (choice word)).val := by
  simp only [advance, Vector.getElem_set, ↓reduceIte,
    Nat.reduceEqDiff, stored, two, sixtyFour]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have stateBound := state.isLt
  have wordBound := word.toNat_lt
  have first : word.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  have second : word.toNat % 4 / 2 < 2 := by omega
  have bitIdentity : word.toNat / 2 % 2 = word.toNat % 4 / 2 := by omega
  have firstIdentity : word.toNat % 4 % 2 = word.toNat % 2 := by omega
  dsimp only [step, choice]
  rw [bitIdentity, firstIdentity]
  have firstCases : word.toNat % 2 = 0 ∨ word.toNat % 2 = 1 := by omega
  have secondCases : word.toNat % 4 / 2 = 0 ∨ word.toNat % 4 / 2 = 1 := by omega
  rcases firstCases with first | first <;>
    rcases secondCases with second | second <;>
    simp only [first, second] <;> norm_num at * <;> try split_ifs
  all_goals
    have validState : state.val < 65 := state.isLt
    omega

theorem finish_execute {W : Nat} (m : Fin 33) (source : Fin W → UInt64)
    (registers : Vector UInt64 8) (state : State)
    (stored : registers[0] = UInt64.ofNat state.val) :
    (finish m).execute source registers = failure m state := by
  have sm := m.isLt
  have ss := state.isLt
  rw [finishRegisters_execute]
  simp only [finishRegisters, Vector.getElem_set, ↓reduceIte, Nat.reduceEqDiff, stored]
  have lower : (UInt64.ofNat state.val < UInt64.ofNat (33 - m.val)) ↔
      state.val ≤ 32 - m.val := by
    rw [UInt64.lt_iff_toNat_lt]
    change state.val % UInt64.size < (33 - m.val) % UInt64.size ↔ _
    rw [Nat.mod_eq_of_lt (by change state.val < 18446744073709551616; omega),
      Nat.mod_eq_of_lt (by change 33 - m.val < 18446744073709551616; omega)]
    omega
  have upper : (UInt64.ofNat state.val < UInt64.ofNat (32 + m.val)) ↔
      ¬ 32 + m.val ≤ state.val := by
    rw [UInt64.lt_iff_toNat_lt]
    change state.val % UInt64.size < (32 + m.val) % UInt64.size ↔ _
    rw [Nat.mod_eq_of_lt (by change state.val < 18446744073709551616; omega),
      Nat.mod_eq_of_lt (by change 32 + m.val < 18446744073709551616; omega)]
    omega
  simp only [lower, upper]
  by_cases lo : state.val ≤ 32 - m.val <;>
    by_cases hi : 32 + m.val ≤ state.val <;> simp [lo, hi, failure]

def loop (m : Fin 33) : (n : Nat) → Code n 8
  | 0 => finish m
  | n + 1 => stepCode 0 ((loop m n).reindex Fin.succ)

def compile (n : Nat) (initial : State) (m : Fin 33) : Code n 8 :=
  .step 0 (.constant (UInt64.ofNat initial.val)) <|
  .step 1 (.constant 2) <|
  .step 2 (.constant 64) (loop m n)

theorem loop_execute (m : Fin 33) (n : Nat) (state : State)
    (source : Fin n → UInt64) (registers : Vector UInt64 8)
    (stored : registers[0] = UInt64.ofNat state.val)
    (two : registers[1] = 2) (sixtyFour : registers[2] = 64) :
    (loop m n).execute source registers = failure m (wordRun n state source) := by
  induction n generalizing state registers with
  | zero => exact finish_execute m source registers state stored
  | succ n ih =>
      rw [loop, stepCode_execute, Code.execute_reindex]
      have constants := advance_constants registers (source 0)
      exact ih (step state (choice (source 0))) (source ∘ Fin.succ)
        (advance registers (source 0)) (advance_state registers (source 0) state stored two sixtyFour)
        (constants.1.trans two) (constants.2.trans sixtyFour)

/-- Universal correspondence with the already analyzed native UInt16 runner.
No implementation equality or operation budget is assumed by the caller. -/
theorem compile_run (n : Nat) (initial : State) (m : Fin 33) :
    (compile n initial m).run = fun source => failure m (wordRun n initial source) := by
  funext source
  unfold compile Code.run
  simp only [Code.execute, Operation.eval]
  apply loop_execute
  all_goals simp

theorem finish_work {W : Nat} (m : Fin 33) : (finish (W := W) m).work = 80 := rfl

theorem stepCode_work {W : Nat} (i : Fin W) (next : Code W 8) :
    (stepCode i next).work = 119 + next.work := by
  simp [stepCode, Code.work, Operation.work]
  omega

theorem loop_work (m : Fin 33) (n : Nat) : (loop m n).work = 119 * n + 80 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, stepCode_work, Code.work_reindex, ih]; omega

/-- This exact cost includes reading all n words, eight registers, every
operand read, and a full eight-register copy at each instruction. -/
theorem compile_cost (n : Nat) (initial : State) (m : Fin 33) :
    (compile n initial m).cost = 120 * n + 118 := by
  simp only [compile, Code.cost, Code.work, Operation.work, loop_work]
  omega

end Stochastic.BFloat16Quadratic.Circuit
