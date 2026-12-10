-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Continuous.Algorithm
public import Stochastic.Randomness.LawApproxBind
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ContinuousSampling.Algorithm
open scoped ENNReal
variable {α β : Type*}

/-- A uniform upper bound on draws, including every adaptive branch. A pure
return may leave part of the budget unused. -/
inductive Budget : Algorithm α → Nat → Prop where
  | pure (value : α) (budget : Nat) : Budget (.pure value) budget
  | sample (distribution : Distribution) (next : Float → Algorithm α) (budget : Nat)
      (continuations : ∀ value, Budget (next value) budget) :
      Budget (.sample distribution next) (budget+1)
  | uniform (count : Nat) (plan : UniformPlan count) (next : Fin count → Algorithm α) (budget : Nat)
      (continuations : ∀ value, Budget (next value) budget) :
      Budget (.uniform count plan next) (budget+1)

theorem compile_bind (program : Algorithm α) (next : α → Algorithm β) :
    compile (program.bind next) = (compile program).bind (fun value => compile (next value)) := by
  induction program with
  | pure value => rfl
  | sample distribution continuation ih =>
      simp only [bind,compile,Program.bind_assoc]
      congr 1
      funext value
      exact ih value
  | uniform count plan continuation ih =>
      simp only [bind,compile,Program.bind_assoc]
      congr 1
      funext value
      exact ih value

theorem idealLaw_bind (program : Algorithm α) (next : α → Algorithm β) :
    idealLaw (program.bind next) = (idealLaw program).bind (fun value => idealLaw (next value)) := by
  induction program with
  | pure value => simp only [bind,idealLaw,PMF.pure_bind]
  | sample distribution continuation ih =>
      simp only [bind,idealLaw,PMF.bind_bind]
      congr 1
      funext value
      exact ih value
  | uniform count plan continuation ih =>
      simp only [bind,idealLaw,PMF.bind_bind]
      congr 1
      funext value
      exact ih value

/-- One program determines both its execution and rounded continuous law.
Each draw contributes at most 2^-128 to either all-event error direction. -/
theorem budget_laws {program : Algorithm α} {budget : Nat} (hbudget : Budget program budget) :
    LawApproximation (compile program).law (idealLaw program) 1
        ((budget : ENNReal)*ENNReal.ofReal (1/2^128)) ∧
      LawApproximation (idealLaw program) (compile program).law 1
        ((budget : ENNReal)*ENNReal.ofReal (1/2^128)) := by
  let _ : Finite Float := Finite.of_injective (fun value : Float => SplitMix.finEquiv value.toBits)
    (SplitMix.finEquiv.injective.comp Numeric.float_toBits_injective)
  let _ : Fintype Float := Fintype.ofFinite Float
  induction hbudget with
  | pure value budget =>
      constructor <;> constructor <;> intro event
      all_goals
        simp only [compile,idealLaw,Program.law_pure,one_mul]
        exact le_add_of_nonneg_right bot_le
  | sample distribution next budget continuations ih =>
      have hsum : ENNReal.ofReal (1/2^128)+(budget : ENNReal)*ENNReal.ofReal (1/2^128) =
          ((budget+1 : Nat) : ENNReal)*ENNReal.ofReal (1/2^128) := by
        simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      constructor
      · have h := LawApproximation.bind_finite distribution.law_approximation (fun value => (ih value).1)
        simpa only [compile,Program.law_bind,idealLaw,hsum] using h
      · have h := LawApproximation.bind_finite distribution.reverse_law_approximation
          (fun value => (ih value).2)
        simpa only [compile,Program.law_bind,idealLaw,hsum] using h
  | uniform count plan next budget continuations ih =>
      have hsum : ENNReal.ofReal (1/2^128)+(budget : ENNReal)*ENNReal.ofReal (1/2^128) =
          ((budget+1 : Nat) : ENNReal)*ENNReal.ofReal (1/2^128) := by
        simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      constructor
      · have h := LawApproximation.bind_finite plan.laws.1 (fun value => (ih value).1)
        simpa only [compile,Program.law_bind,idealLaw,hsum] using h
      · have h := LawApproximation.bind_finite plan.laws.2 (fun value => (ih value).2)
        simpa only [compile,Program.law_bind,idealLaw,hsum] using h

theorem draw_budget (distribution : Distribution) : Budget (draw distribution) 1 :=
  Budget.sample distribution Algorithm.pure 0 (fun value => Budget.pure value 0)

theorem uniform_budget {count : Nat} (plan : UniformPlan count) : Budget (drawUniform plan) 1 :=
  Budget.uniform count plan Algorithm.pure 0 (fun value => Budget.pure value 0)

theorem budget_event_upper {program : Algorithm α} {budget : Nat} (hbudget : Budget program budget)
    (event : Set α) : (compile program).law.toOuterMeasure event ≤
      (idealLaw program).toOuterMeasure event+(budget : ENNReal)*ENNReal.ofReal (1/2^128) := by
  simpa only [one_mul] using (budget_laws hbudget).1.event_bound event

theorem budget_event_lower {program : Algorithm α} {budget : Nat} (hbudget : Budget program budget)
    (event : Set α) : (idealLaw program).toOuterMeasure event ≤
      (compile program).law.toOuterMeasure event+(budget : ENNReal)*ENNReal.ofReal (1/2^128) := by
  simpa only [one_mul] using (budget_laws hbudget).2.event_bound event

end Stochastic.ContinuousSampling.Algorithm
