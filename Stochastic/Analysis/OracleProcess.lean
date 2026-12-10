-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.DrivenProcess

@[expose] public section

namespace Stochastic.CountableOracle

open MeasureTheory ProbabilityTheory

/-- A countably indexed oracle records the measurable conditions required by
adaptive queries, independently of any particular probability law. -/
structure Oracle (α ι β : Type*) [MeasurableSpace α] [MeasurableSpace β] where
  evaluate : α → ι → β
  measurable : ∀ i, Measurable (fun x => evaluate x i)

/-- A state-dependent bounded search selects an oracle value, followed by a
fresh additive innovation. Both search decisions and the selected value can
depend on the state observed so far. -/
def boundedUpdate (values : Oracle ℝ Nat ℝ) (probe : Oracle ℝ Nat Bool)
    (fuel lower upper : Nat) (pair : ℝ × ℝ) : ℝ :=
  values.evaluate pair.1
    (FloatLib.Numerics.bisect (probe.evaluate pair.1) fuel lower upper) + pair.2

@[fun_prop] theorem measurable_boundedUpdate (values : Oracle ℝ Nat ℝ)
    (probe : Oracle ℝ Nat Bool) (fuel lower upper : Nat) :
    Measurable (boundedUpdate values probe fuel lower upper) := by
  unfold boundedUpdate
  stoch_measurability
  all_goals first
    | exact (values.measurable _).comp measurable_fst
    | exact (probe.measurable _).comp measurable_fst

/-- The obligation tracker and footprint extractor are used together on an
adaptive recursive process over real-valued innovations. -/
theorem bounded_process_conditional (values : Oracle ℝ Nat ℝ) (probe : Oracle ℝ Nat Bool)
    (fuel lower upper : Nat) (initial : ℝ) (n : Nat) (μ : Nat → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    HasCondDistrib
      (DrivenProcess.process (boundedUpdate values probe fuel lower upper)
        (measurable_boundedUpdate values probe fuel lower upper) initial (n+1))
      (DrivenProcess.process (boundedUpdate values probe fuel lower upper)
        (measurable_boundedUpdate values probe fuel lower upper) initial n)
      (ConditionalKernel.update (Kernel.const ℝ (μ n)) (boundedUpdate values probe fuel lower upper))
      (Measure.infinitePi μ) :=
  DrivenProcess.transition_law _ _ initial n μ

end Stochastic.CountableOracle
