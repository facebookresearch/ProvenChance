-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sketch.AMSConcentration

@[expose] public section

namespace Stochastic.AMS

open MeasureTheory

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving Repr, DecidableEq

def interval (estimate epsilon : ℚ) : Interval :=
  ⟨estimate/(1+epsilon),estimate/(1-epsilon)⟩

structure Plan where
  rows : Nat
  positive : 0 < rows
  epsilon : ℚ
  epsilon_positive : 0 < epsilon
  epsilon_lt_one : epsilon < 1

structure NonemptyStream where
  values : List Key
  nonempty : values ≠ []

theorem covers_of_relative (estimate truth epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hepsilon1 : epsilon < 1) (herror : |estimate-truth| ≤ epsilon*truth) :
    estimate/(1+epsilon) ≤ truth ∧ truth ≤ estimate/(1-epsilon) := by
  have hl := (le_abs_self (estimate-truth)).trans herror
  have hu := (neg_le_abs (estimate-truth)).trans herror
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < 1+epsilon)).mpr
    nlinarith
  · apply (le_div_iff₀ (by linarith : 0 < 1-epsilon)).mpr
    nlinarith

theorem interval_coverage (rows : Nat) (hrows : 0 < rows) (data : List Key) (hdata : data ≠ [])
    (epsilon : ℚ) (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    (EntropyVector.seedProgram (rows*2)).law.toMeasure {source |
      target data < ((interval (estimate rows data source) epsilon).lower : ℝ) ∨
      ((interval (estimate rows data source) epsilon).upper : ℝ) < target data} ≤
      ENNReal.ofReal (2/((rows : ℝ)*(epsilon : ℝ)^2)) := by
  apply (measure_mono (show _ ⊆ {source | (epsilon : ℝ)*target data ≤
    |(estimate rows data source : ℝ)-target data|} from ?_)).trans
    (relative_error rows hrows data hdata (epsilon : ℝ) (Rat.cast_pos.mpr hepsilon))
  intro source houtside
  change target data < ((interval (estimate rows data source) epsilon).lower : ℝ) ∨
    ((interval (estimate rows data source) epsilon).upper : ℝ) < target data at houtside
  by_contra h
  change ¬ (epsilon : ℝ)*target data ≤ |(estimate rows data source : ℝ)-target data| at h
  have herror := le_of_lt (lt_of_not_ge h)
  have hcover := covers_of_relative (estimate rows data source : ℝ) (target data) (epsilon : ℝ)
    (Rat.cast_pos.mpr hepsilon) (by exact_mod_cast hepsilon1) herror
  simp only [interval,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_one] at houtside
  exact houtside.elim (fun hl => (not_lt_of_ge hcover.1) hl) (fun hu => (not_lt_of_ge hcover.2) hu)

/-- Validated plans and streams discharge all numerical and nonempty-input
side conditions. The joint source is the explicit executable reference law. -/
theorem Plan.coverage (plan : Plan) (data : NonemptyStream) :
    (EntropyVector.seedProgram (plan.rows*2)).law.toMeasure {source |
      target data.values < ((interval (estimate plan.rows data.values source) plan.epsilon).lower : ℝ) ∨
      ((interval (estimate plan.rows data.values source) plan.epsilon).upper : ℝ) < target data.values} ≤
      ENNReal.ofReal (2/((plan.rows : ℝ)*(plan.epsilon : ℝ)^2)) :=
  interval_coverage plan.rows plan.positive data.values data.nonempty
    plan.epsilon plan.epsilon_positive plan.epsilon_lt_one

end Stochastic.AMS
