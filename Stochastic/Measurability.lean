-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Measurability
public import Stochastic.Law
public import Stochastic.Measurability.Automation

@[expose] public section

/-!
# Routine side conditions for stochastic programs

These tactics use the actual discrete or finite space instances in the context.
They do not add assumptions or suppress goals that cannot be proved.
-/

namespace Stochastic

@[fun_prop] theorem measurable_rat_cast : Measurable (fun q : ℚ => (q : ℝ)) :=
  Measurable.of_discrete

/-- Discharge routine goals and structurally track remaining measurable oracle
and side-condition obligations as named goals in the proof state. -/
macro "stoch_measurability" : tactic =>
  `(tactic| first
    | exact Measurable.of_discrete
    | exact MeasurableSet.of_discrete
    | exact MeasureTheory.AEStronglyMeasurable.of_discrete
    | exact Measurable.of_discrete.aemeasurable
    | fun_prop
    | measurability
    | stoch_measurability_track)

/-- Discharge integrability and finite moments on finite probability spaces. -/
macro "stoch_integrability" : tactic =>
  `(tactic| first
    | exact MeasureTheory.Integrable.of_finite
    | exact Stochastic.Program.integrable_law _ _
    | exact MeasureTheory.MemLp.of_discrete
    | fun_prop)

end Stochastic
