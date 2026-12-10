-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Dependency.Inference

@[expose] public section

namespace StochasticTests

open Stochastic MeasureTheory ProbabilityTheory

def inferred : DependentValue ℝ ℝ :=
  dependencies% fun tape => let copy := tape 2; (tape 0 + copy) * copy

theorem inferred_sites : inferred.sites = {0, 2} := by decide

theorem inferred_value (tape : Nat → ℝ) :
    inferred.realize tape = (tape 0 + tape 2) * tape 2 := rfl

def inferredCopy : DependentValue ℝ ℝ :=
  dependencies% fun tape => let copy := tape 2; copy + copy

theorem inferred_copy_sites : inferredCopy.sites = {2} := by decide

theorem inferred_copy_overlap : ¬ Disjoint inferred.sites inferredCopy.sites := by decide

example (_hidden : (Nat → ℝ) → ℝ) : True := by
  fail_if_success
    let invalid : DependentValue ℝ ℝ := dependencies% fun tape => _hidden tape
  trivial

example : True := by
  fail_if_success
    let invalid : DependentValue ℝ ℝ := dependencies% fun tape => tape (Nat.floor (tape 0))
  trivial

example (μ : Nat → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : IndepFun inferred.realize inferredCopy.realize (Measure.infinitePi μ)) :
    IndepFun inferred.realize inferredCopy.realize (Measure.infinitePi μ) := by
  fail_if_success stoch_independence
  exact h

end StochasticTests
