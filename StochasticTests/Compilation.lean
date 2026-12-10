-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import StochasticTests.Research
public import Stochastic.Sampling.Adaptive
public import Stochastic.Sampling.Constant

@[expose] public section

namespace StochasticTests.Compilation

open Stochastic MeasureTheory

noncomputable def sumRelation (x : ℝ) (q : ℚ) : Prop := |(q : ℝ)-x| ≤ 1/4

theorem measurable_sumRelation : MeasurableSet {xy : ℝ × ℚ | sumRelation xy.1 xy.2} := by
  unfold sumRelation
  exact measurableSet_le (by fun_prop) measurable_const

noncomputable def sumModel : Probability ℝ := prob do
  x ← Probability.uniformUnit;
  y ← Probability.uniformUnit;
  return x+y

def continuation : Sampler.Continuation
    (fun x : ℝ => Probability.uniformUnit.map (fun y => x+y) (by fun_prop))
    (fun (x : ℝ) (q : ℚ) => |(q : ℝ)-x| ≤ (8 : ℝ)⁻¹) sumRelation :=
  Sampler.Continuation.fromNoise (Sampler.uniform 8 (by decide))
    (fun (x y : ℝ) => x+y) (fun (q r : ℚ) => q+r)
    (by intro x; fun_prop) (by intro q; stoch_measurability)
    (by fun_prop) (by stoch_measurability) sumRelation measurable_sumRelation
    (by
      intro x q y r hx hy
      unfold sumRelation
      push_cast
      have ht := abs_add_le ((q : ℝ)-x) ((r : ℝ)-y)
      rw [show (q : ℝ)-x+((r : ℝ)-y) = ((q : ℝ)+r)-(x+y) by ring] at ht
      norm_num at hx hy
      linarith)

/-- The compiled adaptive sampler has exactly the ordinary `prob do` model. -/
def adaptive : Sampler sumModel sumRelation :=
  (Sampler.uniform 8 (by decide)).bind
    (fun x : ℝ => Probability.uniformUnit.map (fun y => x+y) (by fun_prop))
    (by fun_prop) sumRelation measurable_sumRelation continuation

example : adaptive.program =
    (UnitUniform.implementation 8 (by decide)).bind
      (fun q => (UnitUniform.implementation 8 (by decide)).map (fun r => q+r)) := rfl

theorem pair_model :
    (Probability.uniformUnit.pair Probability.uniformUnit).map
      (fun xy : ℝ × ℝ => xy.1+xy.2) (by fun_prop) = sumModel := by
  rw [Probability.pair_eq_bind]
  apply Probability.ext
  change (Probability.uniformUnit.measure.bind
    (fun x => Probability.uniformUnit.measure.map (Prod.mk x))).map
      (fun xy : ℝ × ℝ => xy.1+xy.2) =
    Probability.uniformUnit.measure.bind (fun x => Probability.uniformUnit.measure.map (fun y => x+y))
  rw [Measure.map_bind Measurable.map_prodMk_left.aemeasurable (by fun_prop)]
  congr 1
  funext x
  rw [Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

def fixed : Sampler sumModel sumRelation := Research.sumSampler.transport pair_model

example : fixed.program = Research.sumSampler.program := rfl

example (p : Program (Fin 3)) : (Sampler.fromProgram p).program = p := rfl

example : True := by
  fail_if_success
    have _ : Sampler sumModel (fun (_x : ℝ) (_q : ℚ) => False) := adaptive
  trivial

end StochasticTests.Compilation
