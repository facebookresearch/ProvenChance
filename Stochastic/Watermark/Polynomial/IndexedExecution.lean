-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.IndexedMoments
@[expose] public section

namespace Stochastic.WatermarkPolynomialIndexed
open MeasureTheory Numeric
open scoped ENNReal

def gammaNative {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : Float :=
  let replies := wordVector plan source
  WatermarkBoundedKernel.native plan.base.document.pvaluePlan (fun i : Fin (n+1) => replies[i.val])

theorem gamma_calibrated {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (count_budget : n+1 ≤ W*2) (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure
      {source | IEEE.real (gammaNative plan source) ≤ alpha} ≤ ENNReal.ofReal alpha := by
  have law := BinaryGenerator.tuple_law (points plan) (points_injective plan) count_budget plan.base.field_budget
  have h := WatermarkEntropy.word_program_calibrated plan.base.document.pvaluePlan alpha h0 h1
  have hl : (EntropyVector.seedProgram W).law.map
      (fun source => fun i : Fin (n+1) => (wordVector plan source)[i.val]) =
      (WatermarkEntropy.wordProgram (n+1)).law := by
    simpa only [wordVector_correct,FinitePolynomial.seedProgram,WatermarkEntropy.wordProgram] using! law
  rw [← hl,PMF.toOuterMeasure_map_apply] at h
  exact h

def native {Context : Type*} {n W : Nat} (plan : Plan Context n W) (source : EntropyVector.Words W) : Float :=
  if n+1 ≤ W*2 then gammaNative plan source else momentNative plan plan.base.moment source

theorem finite {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : (native plan source).isFinite = true := by
  unfold native
  split_ifs
  · exact WatermarkBoundedKernel.native_finite _ _
  · exact momentNative_finite _ _ _

theorem calibrated {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | IEEE.real (native plan source) ≤ alpha} ≤
      ENNReal.ofReal alpha := by
  unfold native
  split_ifs with h
  · exact gamma_calibrated plan h alpha h0 h1
  · exact moment_calibrated plan plan.base.moment plan.base.moment_positive plan.base.moment_limit
      plan.base.field_budget alpha h0 h1

/-- Identifier validation precedes the whole-key byte read. -/
def fromSource {Context : Type*} {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W)
    (identifiers : Vector (Fin BinaryGenerator.cardinal) (n+1)) (reader : USize → IO ByteArray) : IO (Option Float) := do
  match checked base identifiers with
  | none => return none
  | some plan =>
      let words ← EntropyVector.fromSource reader W
      return some (native plan words)

end Stochastic.WatermarkPolynomialIndexed
