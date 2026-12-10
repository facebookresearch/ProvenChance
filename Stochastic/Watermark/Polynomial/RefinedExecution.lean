-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Refined
public import Stochastic.Watermark.RegistryExecution
@[expose] public section

namespace Stochastic.WatermarkPolynomial
open MeasureTheory Numeric
open scoped ENNReal

/-- The original complete-tuple Gamma branch is retained; longer documents
use the proved minimum of variance and even-moment envelopes. -/
def KeyPlan.refinedNative {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (source : EntropyVector.Words W) : Float :=
  if n+1 ≤ W*2 then gammaNative plan.document source
  else WatermarkRefined.native (points plan.document) (by omega) plan.moment source

theorem KeyPlan.refined_finite {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (source : EntropyVector.Words W) : (plan.refinedNative source).isFinite=true := by
  unfold KeyPlan.refinedNative
  split_ifs
  · exact gammaNative_finite _ _
  · exact WatermarkRefined.native_finite _ _ _ _

theorem KeyPlan.refined_calibrated {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (alpha : ℝ) (h0 : 0≤alpha) (h1 : alpha≤1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | IEEE.real (plan.refinedNative source)≤alpha} ≤
      ENNReal.ofReal alpha := by
  unfold KeyPlan.refinedNative
  split_ifs with h
  · exact gamma_calibrated plan.document h plan.field_budget alpha h0 h1
  · exact WatermarkRefined.calibrated (points plan.document) (points_injective plan.document)
      (by omega) plan.moment plan.moment_positive plan.moment_limit plan.field_budget alpha h0 h1

def KeyPlan.refinedFromSource {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (reader : USize → IO ByteArray) : IO Float := do
  let words ← EntropyVector.fromSource reader W
  return plan.refinedNative words

def refinedFromSource {Context : Type*} [DecidableEq Context] (inputs : List Context) (W m : Nat)
    (reader : USize → IO ByteArray) : IO (Option Float) := do
  match prepare inputs W m with
  | none => return none
  | some pair => return some (← pair.2.refinedFromSource reader)

end Stochastic.WatermarkPolynomial

namespace Stochastic.WatermarkPolynomialIndexed
open MeasureTheory Numeric
open scoped ENNReal

def refinedNative {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : Float :=
  if n+1≤W*2 then gammaNative plan source
  else WatermarkRefined.native (points plan) (by omega) plan.base.moment source

theorem refined_calibrated {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (alpha : ℝ) (h0 : 0≤alpha) (h1 : alpha≤1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | IEEE.real (refinedNative plan source)≤alpha} ≤
      ENNReal.ofReal alpha := by
  unfold refinedNative
  split_ifs with h
  · exact gamma_calibrated plan h alpha h0 h1
  · exact WatermarkRefined.calibrated (points plan) (points_injective plan) (by omega)
      plan.base.moment plan.base.moment_positive plan.base.moment_limit plan.base.field_budget alpha h0 h1

end Stochastic.WatermarkPolynomialIndexed
