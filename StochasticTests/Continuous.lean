-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Transition
public import Stochastic.Conditional
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace StochasticTests

open Stochastic MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable def dependentNormal : Stochastic.Probability ℝ :=
  prob do x ← Stochastic.Probability.normal 0 1;
    y ← Stochastic.Probability.normal x 1;
    return x + y

theorem dependentNormal_normalized : IsProbabilityMeasure dependentNormal.measure := inferInstance

noncomputable def randomWalkStep : Transition ℝ ℝ :=
  Transition.normal id (fun _ => 1) measurable_id measurable_const

theorem randomWalkStep_law (x : ℝ) : (randomWalkStep.law x).measure = gaussianReal x 1 := rfl

theorem continuous_conditional_law :
    condDistrib Prod.snd Prod.fst
      ((Stochastic.Probability.normal 0 1).joint
        (fun x => Stochastic.Probability.normal x 1)
        (by stoch_measurability)).measure =ᵐ[(Stochastic.Probability.normal 0 1).measure]
      (⟨fun x => gaussianReal x 1, by fun_prop⟩ : Kernel ℝ ℝ) :=
  Stochastic.Probability.conditional_joint _ _ _

end StochasticTests
