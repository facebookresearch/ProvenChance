-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalBlock.Execution
@[expose] public section

namespace Stochastic.CategoricalDigits
open MeasureTheory
open scoped ENNReal

/-- Total cost of the actual unbounded block driver. Nontermination costs
infinity; the expectation never conditions away an unsuccessful execution. -/
noncomputable def BlockPlan.streamCost {M n : Nat} (plan : BlockPlan M n)
    (bits : Nat → Bool) : ENNReal :=
  match plan.streamExecution bits with
  | none => ⊤
  | some ((_,cost),_) => cost

theorem BlockPlan.streamCost_correct {M n : Nat} (plan : BlockPlan M n)
    (bits : Nat → Bool) : plan.streamCost bits = (plan.data.block n).streamCost bits := by
  calc
    plan.streamCost bits = plan.weights.streamCost bits := by
      unfold BlockPlan.streamCost BlockPlan.streamExecution BlockPlan.runUnbounded
      change (match (plan.weights.streamExecution bits).bind (fun result =>
        some ((Vector.ofFn ((blockIndex M n).symm result.1.1),result.1.2),result.2)) with
        | none => ⊤ | some ((_,cost),_) => (cost : ENNReal)) = _
      unfold Weights.streamCost
      cases h : plan.weights.streamExecution bits <;> rfl
    _ = (plan.data.block n).streamCost bits :=
      congrArg (fun data => data.streamCost bits) plan.weights_correct

theorem BlockPlan.finite_expected_cost {M n : Nat} (plan : BlockPlan M n) :
    (∫⁻ bits, plan.streamCost bits ∂FairBitStream.measure) < ⊤ := by
  simp_rw [plan.streamCost_correct]
  exact (plan.data.block n).streamCost_finite_expectation

/-- The amortized entropy window applies to the actual returned bit count,
including infinite cost on divergent streams, for every admitted native plan. -/
theorem BlockPlan.amortized_entropy {M n : Nat} (plan : BlockPlan M n) :
    plan.data.entropy ≤ (∫⁻ bits, plan.streamCost bits ∂FairBitStream.measure).toReal / n ∧
      (∫⁻ bits, plan.streamCost bits ∂FairBitStream.measure).toReal / n <
        plan.data.entropy + 2 / n := by
  simp_rw [plan.streamCost_correct]
  exact plan.data.block_amortized_entropy n plan.positive_count

theorem BlockPlan.redundancy {M n : Nat} (plan : BlockPlan M n)
    (epsilon : ℝ) (hbudget : 2 / (n : ℝ) ≤ epsilon) :
    (∫⁻ bits, plan.streamCost bits ∂FairBitStream.measure).toReal / n <
      plan.data.entropy + epsilon := by
  simp_rw [plan.streamCost_correct]
  exact plan.data.block_redundancy n plan.positive_count epsilon hbudget

end Stochastic.CategoricalDigits
