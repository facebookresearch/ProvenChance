-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.Guarantees
public import Stochastic.Randomness.SeedLaw

@[expose] public section

namespace Stochastic.CLI

open MeasureTheory
open scoped ENNReal

/-- Quantitative source robustness for the functions used by all actual
fixed-horizon finite-seed CLI backends, including their numerical radii. -/
theorem finiteFixed_source_bound (source : PMF UInt64) (certificate : SeedLaw.Certificate source)
    (config : Config) (observations : Dataset Input.Number) (ε : ℚ) (hε : 0 < ε) :
    source.toOuterMeasure {seed |
      Numeric.Total.bad (rationalPopulationMean (fun i => (observations.get i).rational))
        (ε + FiniteMean.bias observations.values.size observations.nonempty
          (fun i => (observations.get i).rational)) (finiteFixed config observations seed)} ≤
      ENNReal.ofReal (certificate.bound (FiniteMean.probabilityBound config.samples
        observations.values.size observations.nonempty (fun i => (observations.get i).rational) ε) : ℝ) :=
  certificate.transfer _ _ (FiniteMean.probabilityBound_nonneg _ _ _ _ _)
    (finiteFixed_bound config observations ε hε)

theorem finiteStopped_source_timeout_bound (source : PMF UInt64)
    (certificate : SeedLaw.Certificate source) (config : Config)
    (observations : Dataset Input.Number) (tolerance : ℚ) :
    source.toOuterMeasure {seed | (finiteStopped config observations tolerance seed).halted = false} ≤
      ENNReal.ofReal (certificate.bound (FiniteSGD.timeoutBound config.samples observations.values.size
        observations.nonempty (fun i => (observations.get i).rational) tolerance) : ℝ) :=
  certificate.transfer _ _ (FiniteSGD.timeoutBound_nonneg _ _ _ _ _)
    (finiteStopped_timeout_bound config observations tolerance)

/-- Conditioning on seed acceptance exposes the actual acceptance mass. This
does not turn a data-dependent choice of algorithm or threshold into a fixed
event: those choices need their own model bound. -/
theorem finiteFixed_selected_source_bound (source : PMF UInt64)
    (certificate : SeedLaw.Certificate source) (accepted : Set UInt64)
    (ha : 0 < source.toOuterMeasure accepted) (config : Config)
    (observations : Dataset Input.Number) (ε : ℚ) (hε : 0 < ε) :
    LawApproximation.conditionalMass source {seed |
      Numeric.Total.bad (rationalPopulationMean (fun i => (observations.get i).rational))
        (ε + FiniteMean.bias observations.values.size observations.nonempty
          (fun i => (observations.get i).rational)) (finiteFixed config observations seed)} accepted ≤
      min 1 ((ENNReal.ofReal (certificate.scale : ℝ) *
        ENNReal.ofReal (FiniteMean.probabilityBound config.samples observations.values.size
          observations.nonempty (fun i => (observations.get i).rational) ε : ℝ) +
        ENNReal.ofReal (certificate.slack : ℝ)) / source.toOuterMeasure accepted) :=
  certificate.sound.conditional_transfer _ accepted ha (finiteFixed_bound config observations ε hε)

end Stochastic.CLI
