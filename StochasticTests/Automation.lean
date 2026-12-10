-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.OracleProcess
public import Stochastic.Analysis.SGD

@[expose] public section

namespace StochasticTests.Automation

open Stochastic MeasureTheory ProbabilityTheory

theorem adaptive_query (oracle : CountableOracle.Oracle ℝ Nat ℝ)
    (query : ℝ → Nat) (hq : Measurable query) :
    Measurable (fun x => oracle.evaluate x (query x)) := by
  stoch_measurability
  exact oracle.measurable _

theorem bounded_search (probe : CountableOracle.Oracle ℝ Nat Bool) :
    Measurable (fun x => FloatLib.Numerics.bisect (probe.evaluate x) 8 0 256) := by
  stoch_measurability
  exact probe.measurable _

theorem bounded_first_rung (probe : CountableOracle.Oracle ℝ Nat Bool) :
    Measurable (fun x => FloatLib.Floats.Formats.BinaryInterchange.Model.AlgebraicRounding.firstRung
      (probe.evaluate x) 256 8 1) := by
  stoch_measurability
  exact probe.measurable _

theorem unknown_oracle_remains (_f : ℝ → ℝ) : True := by
  fail_if_success
    have : Measurable _f := by solve | stoch_measurability
  trivial

def nonlinearUpdate (pair : ℝ × ℝ) : ℝ := pair.1^2+pair.2

theorem nonlinear_update_measurable : Measurable nonlinearUpdate := by
  unfold nonlinearUpdate
  stoch_measurability

theorem nonlinear_transition (initial : ℝ) (n : Nat) (μ : Nat → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    HasCondDistrib
      (DrivenProcess.process nonlinearUpdate nonlinear_update_measurable initial (n+1))
      (DrivenProcess.process nonlinearUpdate nonlinear_update_measurable initial n)
      (ConditionalKernel.update (Kernel.const ℝ (μ n)) nonlinearUpdate) (Measure.infinitePi μ) :=
  DrivenProcess.transition_law _ _ initial n μ

theorem reused_coordinate_not_fresh (μ : Nat → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] : True := by
  fail_if_success
    have : HasCondDistrib
        (fun tape : Nat → ℝ => nonlinearUpdate (tape 0,tape 0))
        (DependentValue.sample (Base := ℝ) 0).realize
        (ConditionalKernel.update (Kernel.const ℝ (μ 0)) nonlinearUpdate) (Measure.infinitePi μ) := by
      solve | stoch_conditional
  trivial

end StochasticTests.Automation
