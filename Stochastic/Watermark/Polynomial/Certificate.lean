-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.RegistryExecution
@[expose] public section

namespace Stochastic.WatermarkPolynomialCertificate
open scoped ENNReal

/-- Executed bounded-logarithm calibration for any fixed admitted document,
using either its complete-tuple or even-moment polynomial guarantee. -/
theorem checked_detector {Context : Type*} {n W : Nat}
    (plan : WatermarkPolynomial.KeyPlan Context n W) (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure
      {source | Numeric.IEEE.real (plan.native source) ≤ alpha} ≤ ENNReal.ofReal alpha :=
  plan.calibrated alpha h0 h1

/-- A stable cross-document registry is collision free and preserves the full
option-output calibration guarantee, including missing-context rejections. -/
theorem registry_detector {Context : Type*} [DecidableEq Context] {n W : Nat}
    (registry : WatermarkRegistry.Registry Context) (plan : WatermarkPolynomial.KeyPlan Context n W)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | ∃ output,
      registry.evaluate plan source = some output ∧ Numeric.IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha :=
  registry.evaluate_calibrated plan alpha h0 h1

end Stochastic.WatermarkPolynomialCertificate
