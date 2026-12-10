-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.RefinedSource
public import Stochastic.Watermark.Polynomial.RefinedTokens
@[expose] public section
namespace Stochastic.WatermarkRefinedCertificate
open MeasureTheory Numeric
open scoped ENNReal

theorem executed_detector {Context : Type*} {n W : Nat} (plan : WatermarkPolynomial.KeyPlan Context n W)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | IEEE.real (plan.refinedNative source) ≤ alpha} ≤
      ENNReal.ofReal alpha := plan.refined_calibrated alpha h0 h1

theorem stable_registry {Context : Type*} [DecidableEq Context] (registry : WatermarkRegistry.Registry Context)
    {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W) (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | ∃ output,
      registry.evaluateRefined base source=some output ∧ IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha :=
  registry.evaluateRefined_calibrated base alpha h0 h1

end Stochastic.WatermarkRefinedCertificate
