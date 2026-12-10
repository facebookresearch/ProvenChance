-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.AdaptiveOracle
public import Stochastic.Randomness.NativeSRVector
public import Stochastic.Numeric.IEEE
@[expose] public section

namespace Stochastic.AdaptiveRounding
open FloatLib.Floats.Formats.BinaryInterchange

/-- Inputs, query sites and later states may depend on the previous native
rounded result. Invalid cells terminate with `none`, before querying entropy. -/
structure Plan (State : Type) where
  cell : State → Option (SRCell.Cell FloatFormat.binary64)
  point : Nat → State → Fin BinaryGenerator.cardinal
  update : State → Float → State

namespace Plan
variable {State : Type}

def program (plan : Plan State) : Nat → State →
    OracleProgram (Fin BinaryGenerator.cardinal) (Fin BinaryGenerator.cardinal) (Option State)
  | 0,state => .pure (some state)
  | steps+1,state => match plan.cell state with
      | none => .pure none
      | some cell => .query (plan.point steps state) fun word =>
          program plan steps (plan.update state (cell.runtime word))

/-- Direct native execution retains exactly the state and failure behavior of
its oracle program, without allocating a full query trace. -/
def run (plan : Plan State) (oracle : Fin BinaryGenerator.cardinal → Fin BinaryGenerator.cardinal) :
    Nat → State → Option State
  | 0,state => some state
  | steps+1,state => match plan.cell state with
      | none => none
      | some cell => run plan oracle steps
          (plan.update state (cell.runtime (oracle (plan.point steps state))))

theorem run_eq_program (plan : Plan State) (oracle) (steps : Nat) (state : State) :
    plan.run oracle steps state = (plan.program steps state).run oracle := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      simp only [run,program]
      split
      · rfl
      · exact ih _

theorem trace_length (plan : Plan State) (steps : Nat) (state : State) (oracle) :
    ((plan.program steps state).trace oracle).1.length ≤ steps := by
  induction steps generalizing state with
  | zero => simp [program,OracleProgram.trace]
  | succ steps ih =>
      simp only [program]
      split
      · simp [OracleProgram.trace]
      · simpa only [OracleProgram.trace,List.length_cons] using Nat.succ_le_succ (ih _)

theorem within (plan : Plan State) (steps : Nat) (state : State) :
    (plan.program steps state).Within steps := by
  intro oracle
  calc
    _ ≤ (((plan.program steps state).trace oracle).1.map Prod.fst).length := List.toFinset_card_le _
    _ = ((plan.program steps state).trace oracle).1.length := List.length_map Prod.fst
    _ ≤ steps := plan.trace_length steps state oracle

/-- Cache the native binary-field counter once when a valid cell actually
needs a query. Zero steps and an invalid initial cell avoid that cache. -/
def execute {W : Nat} (plan : Plan State) (words : EntropyVector.Words W)
    (steps : Nat) (state : State) : Option State :=
  match steps with
  | 0 => some state
  | steps+1 => match plan.cell state with
      | none => none
      | some cell =>
          let oracle := NativeEven.counter words
          plan.run oracle steps (plan.update state (cell.runtime (oracle (plan.point steps state))))

theorem execute_eq_run {W : Nat} (plan : Plan State) (words : EntropyVector.Words W)
    (steps : Nat) (state : State) :
    plan.execute words steps state=plan.run (NativeEven.counter words) steps state := by
  cases steps <;> rfl

theorem program_cell_none (plan : Plan State) (steps : Nat) (state : State)
    (invalid : plan.cell state=none) : plan.program (steps+1) state = .pure none := by
  simp only [program,invalid]

theorem trace_cell_none (plan : Plan State) (steps : Nat) (state : State) (oracle)
    (invalid : plan.cell state=none) :
    ((plan.program (steps+1) state).trace oracle).1=[] := by
  rw [plan.program_cell_none steps state invalid]
  rfl

theorem execute_cell_none {W : Nat} (plan : Plan State) (words : EntropyVector.Words W)
    (steps : Nat) (state : State) (invalid : plan.cell state=none) :
    plan.execute words (steps+1) state=none := by
  simp only [execute,invalid]

theorem execute_eq_program {W : Nat} (plan : Plan State) (words : EntropyVector.Words W)
    (steps : Nat) (state : State) :
    plan.execute words steps state =
      (plan.program steps state).run (BinaryGenerator.seededIndex words) :=
  (plan.execute_eq_run words steps state).trans
    ((congrArg (fun oracle => plan.run oracle steps state) (funext (NativeEven.counter_eq words))).trans
      (plan.run_eq_program (BinaryGenerator.seededIndex words) steps state))

theorem binary_trace_law (plan : Plan State) (steps : Nat) (state : State)
    (W : Nat) (hW : W*2 ≤ BinaryGenerator.cardinal) (budget : steps ≤ W*2) :
    (EntropyVector.seedProgram W).law.map (fun words =>
      (plan.program steps state).trace (BinaryGenerator.seededIndex words)) =
    (OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
      (fun oracle => (plan.program steps state).trace oracle) := by
  apply OracleProgram.binary_trace_law W hW
  intro oracle
  exact (plan.within steps state oracle).trans budget

theorem execute_law (plan : Plan State) (steps : Nat) (state : State)
    (W : Nat) (hW : W*2 ≤ BinaryGenerator.cardinal) (budget : steps ≤ W*2) :
    (EntropyVector.seedProgram W).law.map (fun words => plan.execute words steps state) =
    (OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
      (fun oracle => plan.run oracle steps state) := by
  have h := congrArg (fun law => law.map Prod.snd) (plan.binary_trace_law steps state W hW budget)
  simpa only [PMF.map_comp,Function.comp_def,← OracleProgram.run_eq_trace_value,
    ← plan.execute_eq_program,← plan.run_eq_program] using h

/-- A nonideal physical word source has exactly the supplied domination/slack;
no statistical law is inferred from a fixed deterministic key. -/
theorem source_transfer (plan : Plan State) (steps : Nat) (state : State)
    (W : Nat) (hW : W*2 ≤ BinaryGenerator.cardinal) (budget : steps ≤ W*2)
    (source : PMF (EntropyVector.Words W)) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram W).law scale slack) :
    LawApproximation (source.map (fun words => plan.execute words steps state))
      ((OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
        (fun oracle => plan.run oracle steps state)) scale slack := by
  have h := hsource.map (fun words => plan.execute words steps state)
  rw [plan.execute_law steps state W hW budget] at h
  exact h

end Plan

/-- Adapt each rounding input to the current stored binary64 result. The
remaining-step counter gives distinct sites whenever the horizon is at most
`2^32`. Every accepted step uses the actual FloatLib runtime cell. -/
def sumPlan (increment : Float → ℚ) : Plan Float where
  cell current := do
    let value ← Numeric.rationalValue current
    SRCell.checked FloatFormat.binary64 (value+increment current)
  point remaining _ := ⟨remaining % BinaryGenerator.cardinal,
    Nat.mod_lt _ BinaryGenerator.cardinal_positive⟩
  update _ rounded := rounded

theorem sumPlan_finite (increment : Float → ℚ) (oracle) (steps : Nat)
    (initial final : Float) (finite : initial.isFinite = true)
    (accepted : (sumPlan increment).run oracle steps initial = some final) :
    final.isFinite = true := by
  induction steps generalizing initial with
  | zero =>
      have h : initial = final := Option.some.inj accepted
      simpa only [← h] using finite
  | succ steps ih =>
      simp only [Plan.run] at accepted
      split at accepted
      · contradiction
      · rename_i cell hcell
        exact ih _ (cell.runtime_finite _) accepted

/-- Validate the initial stored Float even when no rounding step is requested.
Every returned value is finite; invalid input and overflow remain `none`. -/
def executeSum {W : Nat} (increment : Float → ℚ) (words : EntropyVector.Words W)
    (steps : Nat) (initial : Float) : Option Float :=
  match Numeric.rationalValue initial with
  | none => none
  | some _ => (sumPlan increment).execute words steps initial

theorem executeSum_finite {W : Nat} (increment : Float → ℚ) (words : EntropyVector.Words W)
    (steps : Nat) (initial final : Float) (accepted : executeSum increment words steps initial=some final) :
    final.isFinite=true := by
  cases decoded : Numeric.rationalValue initial with
  | none => simp only [executeSum,decoded] at accepted; contradiction
  | some value =>
      have execution : (sumPlan increment).execute words steps initial=some final := by
        simpa only [executeSum,decoded] using accepted
      exact sumPlan_finite increment (NativeEven.counter words) steps initial final
        (Numeric.IEEE.finite_of_decode decoded)
        (((sumPlan increment).execute_eq_run words steps initial).symm.trans execution)

def sumProgram (increment : Float → ℚ) (steps : Nat) (initial : Float) :
    OracleProgram (Fin BinaryGenerator.cardinal) (Fin BinaryGenerator.cardinal) (Option Float) :=
  match Numeric.rationalValue initial with
  | none => .pure none
  | some _ => (sumPlan increment).program steps initial

theorem sumProgram_within (increment : Float → ℚ) (steps : Nat) (initial : Float) :
    (sumProgram increment steps initial).Within steps := by
  cases decoded : Numeric.rationalValue initial with
  | none =>
      intro oracle
      simp only [sumProgram,decoded,OracleProgram.trace,OracleProgram.footprint,
        List.map_nil,List.toFinset_nil,Finset.card_empty]
      exact Nat.zero_le _
  | some value =>
      simpa only [sumProgram,decoded] using (sumPlan increment).within steps initial

theorem executeSum_eq_sumProgram {W : Nat} (increment : Float → ℚ) (words : EntropyVector.Words W)
    (steps : Nat) (initial : Float) :
    executeSum increment words steps initial=
      (sumProgram increment steps initial).run (BinaryGenerator.seededIndex words) := by
  cases decoded : Numeric.rationalValue initial with
  | none => simp only [executeSum,sumProgram,decoded,OracleProgram.run]
  | some value =>
      simpa only [executeSum,sumProgram,decoded] using
        (sumPlan increment).execute_eq_program words steps initial

theorem sumProgram_binary_trace_law (increment : Float → ℚ) (steps : Nat) (initial : Float)
    (W : Nat) (hW : W*2 ≤ BinaryGenerator.cardinal) (budget : steps ≤ W*2) :
    (EntropyVector.seedProgram W).law.map (fun words =>
      (sumProgram increment steps initial).trace (BinaryGenerator.seededIndex words))=
    (OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
      (fun oracle => (sumProgram increment steps initial).trace oracle) := by
  apply OracleProgram.binary_trace_law W hW
  intro oracle
  exact (sumProgram_within increment steps initial oracle).trans budget

theorem executeSum_law (increment : Float → ℚ) (steps : Nat) (initial : Float)
    (W : Nat) (hW : W*2 ≤ BinaryGenerator.cardinal) (budget : steps ≤ W*2) :
    (EntropyVector.seedProgram W).law.map (fun words => executeSum increment words steps initial)=
      (OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
        (fun oracle => (sumProgram increment steps initial).run oracle) := by
  have h := congrArg (fun law => law.map Prod.snd)
    (sumProgram_binary_trace_law increment steps initial W hW budget)
  simpa only [PMF.map_comp,Function.comp_def,← OracleProgram.run_eq_trace_value,
    ← executeSum_eq_sumProgram] using h

theorem executeSum_source_transfer (increment : Float → ℚ) (steps : Nat) (initial : Float)
    (W : Nat) (hW : W*2 ≤ BinaryGenerator.cardinal) (budget : steps ≤ W*2)
    (source : PMF (EntropyVector.Words W)) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram W).law scale slack) :
    LawApproximation (source.map (fun words => executeSum increment words steps initial))
      ((OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
        (fun oracle => (sumProgram increment steps initial).run oracle)) scale slack := by
  have h := hsource.map (fun words => executeSum increment words steps initial)
  rw [executeSum_law increment steps initial W hW budget] at h
  exact h

end Stochastic.AdaptiveRounding
