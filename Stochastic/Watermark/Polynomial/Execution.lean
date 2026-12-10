-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Moments
@[expose] public section

namespace Stochastic.WatermarkPolynomial
open MeasureTheory Numeric
open scoped ENNReal

structure KeyPlan (Context : Type*) (n W : Nat) where
  document : WatermarkDetector.Plan Context n
  moment : Nat
  words_positive : 0 < W
  words_limit : W ≤ 16
  moment_positive : 0 < moment
  moment_limit : moment ≤ W

theorem KeyPlan.field_budget {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W) :
    W*2 ≤ BinaryGenerator.cardinal := by
  have h := plan.words_limit
  change W*2 ≤ 2^32
  omega

/-- A profile is validated before assigning identifiers or reading key bytes. -/
def prepare {Context : Type*} [DecidableEq Context] (inputs : List Context) (W m : Nat) :
    Option (Sigma (fun n => KeyPlan Context n W)) :=
  if h : 0 < W ∧ W ≤ 16 ∧ 0 < m ∧ m ≤ W then
    (WatermarkDetector.prepare inputs).map (fun pair =>
      ⟨pair.1,⟨pair.2,m,h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩)
  else none

/-- Gamma calibration is selected exactly within the complete-tuple budget;
longer documents use the proved even-moment p-value. -/
def KeyPlan.native {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (source : EntropyVector.Words W) : Float :=
  if n+1 ≤ W*2 then gammaNative plan.document source else momentNative plan.document plan.moment source

theorem KeyPlan.finite {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (source : EntropyVector.Words W) : (plan.native source).isFinite = true := by
  unfold KeyPlan.native
  split_ifs
  · exact gammaNative_finite _ _
  · exact momentNative_finite _ _ _

theorem KeyPlan.calibrated {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | IEEE.real (plan.native source) ≤ alpha} ≤
      ENNReal.ofReal alpha := by
  unfold KeyPlan.native
  split_ifs with h
  · exact gamma_calibrated plan.document h plan.field_budget alpha h0 h1
  · exact moment_calibrated plan.document plan.moment plan.moment_positive plan.moment_limit
      plan.field_budget alpha h0 h1

/-- Consecutive identifiers are equal exactly when the full retained contexts
are equal. No hash collision assumption is used. -/
theorem context_identifier_exact {Context : Type*} {n : Nat} (plan : WatermarkDetector.Plan Context n)
    (i j : Fin (n+1)) : points plan i = points plan j ↔ plan.at i = plan.at j := by
  constructor
  · intro h
    rw [(points_injective plan) h]
  · intro h
    rw [plan.at_injective h]

def KeyPlan.fromSource {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (reader : USize → IO ByteArray) : IO Float := do
  let words ← EntropyVector.fromSource reader W
  return plan.native words

def fromSource {Context : Type*} [DecidableEq Context] (inputs : List Context) (W m : Nat)
    (reader : USize → IO ByteArray) : IO (Option Float) := do
  match prepare inputs W m with
  | none => return none
  | some pair => return some (← pair.2.fromSource reader)

def fromSystem {Context : Type*} [DecidableEq Context] (inputs : List Context) (W m : Nat) : IO (Option Float) :=
  fromSource inputs W m IO.getRandomBytes

end Stochastic.WatermarkPolynomial
