-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import ProvenChance

@[expose] public section

namespace StochasticTests.ReviewRepairs

open Stochastic MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

def fullSyntax : Program Nat := rand do
  let ticket ← sample[2]
  let (a, b) ← pure (1, 2)
  let mut total := 0
  for j in [a, b] do
    match ticket.val with
    | 0 => total := total + j
    | _ => if j = 1 then total := total + 3 else total := total + 4
  return total

theorem fullSyntax_probability : fullSyntax.exactProb (· == 3) = 1/2 := by
  have h : fullSyntax = Program.draw 2 (by decide) (fun ticket => Program.pure
      (if ticket.val = 0 then 3 else 7)) := by
    change Program.draw 2 _ _ = _
    congr 1
    funext ticket
    fin_cases ticket <;> rfl
  rw [h]
  norm_num [Program.exactProb, Fin.sum_univ_two]

theorem bernoulli_endpoint_zero :
    (FiniteSampling.bernoulli 0 3 (by decide) (by decide)).law true = 0 := by
  rw [FiniteSampling.bernoulli_true]
  simp

theorem bernoulli_endpoint_one :
    (FiniteSampling.bernoulli 3 3 (by decide) (by decide)).law true = 1 := by
  rw [FiniteSampling.bernoulli_true]
  rw [ENNReal.div_self] <;> simp

theorem normalized_weights_one_two :
    (FiniteSampling.bernoulli 1 3 (by decide) (by decide)).law true = (1/3 : ℝ≥0∞) := by
  rw [FiniteSampling.bernoulli_true]
  norm_num

def symbolic (n : Nat) : DependentValue ℝ ℝ :=
  dependencies% fun tape => tape n + tape (n+1)

@[simp] theorem symbolic_sites (n : Nat) : (symbolic n).sites = {n, n+1} := by simp [symbolic]

theorem symbolic_realize (n : Nat) (tape : Nat → ℝ) :
    (symbolic n).realize tape = tape n + tape (n+1) := rfl

theorem history_fresh (n : Nat) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (μ : Nat → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    IndepFun (DependentValue.prefixValue n f hf).realize (DependentValue.sample n).realize
      (Measure.infinitePi μ) := by stoch_independence

theorem symbolic_future (n : Nat) (μ : Nat → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    IndepFun (symbolic n).realize (DependentValue.sample (n+2)).realize (Measure.infinitePi μ) := by
  stoch_independence

example (_hidden : (Nat → ℝ) → ℝ) : True := by
  fail_if_success
    let invalid : DependentValue ℝ ℝ := dependencies% fun tape => _hidden tape
  trivial

example : True := by
  fail_if_success
    let invalid : DependentValue ℝ ℝ := dependencies% fun tape => tape (Nat.floor (tape 0))
  fail_if_success
    let invalid : DependentValue ℝ ℝ := dependencies% fun tape => let tape := fun _ => (0 : ℝ); tape 0
  trivial

example (n : Nat) (μ : Nat → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : IndepFun (symbolic n).realize (DependentValue.sample n).realize (Measure.infinitePi μ)) :
    IndepFun (symbolic n).realize (DependentValue.sample n).realize (Measure.infinitePi μ) := by
  fail_if_success stoch_independence
  exact h

def earlier (n : Nat) : FootprintValue ℝ (({i : Nat | i < n}) → ℝ) :=
  ⟨{i | i < n}, id, measurable_id⟩

def later (n : Nat) : FootprintValue ℝ (({i : Nat | n ≤ i}) → ℝ) :=
  ⟨{i | n ≤ i}, id, measurable_id⟩

theorem infinite_set_independence (n : Nat) (μ : Nat → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IndepFun (earlier n).realize (later n).realize (Measure.infinitePi μ) := by
  apply FootprintValue.independent
  rw [Set.disjoint_left]
  intro i hi hj
  change i < n at hi
  change n ≤ i at hj
  exact (not_lt_of_ge hj) hi

theorem fast_cons_same_function {n : Nat} {α : Type*} (a : α) (f : Fin n → α) :
    FieldSeeds.cons a f = Fin.cons a f := FieldSeeds.cons_eq α n a f

theorem stopping_first : NativeMedian.stopSign (J := 2) (fun _ => some (1 : ℚ))
    (fun _ => (1/2 : ℚ)) = some (0, 1) := by
  norm_num [NativeMedian.stopSign, NativeMedian.selectSign, List.finRange_succ]

theorem stopping_later : NativeMedian.stopSign (J := 2)
    (fun i => if i.val = 0 then some (0 : ℚ) else some 2)
    (fun _ => (1 : ℚ)) = some (1, 2) := by decide

theorem stopping_no_conclusion : NativeMedian.stopSign (J := 2) (fun _ => some (0 : ℚ))
    (fun _ => (1 : ℚ)) = none := by decide

end StochasticTests.ReviewRepairs
