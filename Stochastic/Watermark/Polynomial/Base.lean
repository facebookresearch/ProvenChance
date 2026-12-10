-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.EntropyCalibration
public import Stochastic.Randomness.NativeEven
public import Stochastic.Randomness.AdaptiveOracle
@[expose] public section

namespace Stochastic.WatermarkPolynomial
open MeasureTheory
open scoped ENNReal

/-- Local model coordinates for calibration. Text detection must use registry-derived
identifiers through `WatermarkPolynomialIndexed`; these positions do not encode contexts. -/
def points {Context : Type*} {n : Nat} (plan : WatermarkDetector.Plan Context n) :
    Fin (n+1) → Fin BinaryGenerator.cardinal := fun i =>
  ⟨i.val,i.isLt.trans_le (plan.count_limit.trans (by decide))⟩

theorem points_injective {Context : Type*} {n : Nat} (plan : WatermarkDetector.Plan Context n) :
    Function.Injective (points plan) := by
  intro i j h
  have hv := congrArg (fun point : Fin BinaryGenerator.cardinal => point.val) h
  exact Fin.ext (by simpa only [points] using hv)

/-- Both coefficients and returned words are materialized once. -/
def wordVector {Context : Type*} {n W : Nat} (plan : WatermarkDetector.Plan Context n)
    (source : EntropyVector.Words W) : Vector WatermarkScore.Word (n+1) :=
  let counter := NativeEven.counter source
  Vector.ofFn (fun i => counter (points plan i))

theorem wordVector_correct {Context : Type*} {n W : Nat} (plan : WatermarkDetector.Plan Context n)
    (source : EntropyVector.Words W) (i : Fin (n+1)) :
    (wordVector plan source)[i.val] = BinaryGenerator.seededIndex source (points plan i) := by
  simp only [wordVector,Vector.getElem_ofFn,NativeEven.counter_eq]

def gammaNative {Context : Type*} {n W : Nat} (plan : WatermarkDetector.Plan Context n)
    (source : EntropyVector.Words W) : Float :=
  let replies := wordVector plan source
  WatermarkBoundedKernel.native plan.pvaluePlan (fun i : Fin (n+1) => replies[i.val])

theorem gammaNative_finite {Context : Type*} {n W : Nat} (plan : WatermarkDetector.Plan Context n)
    (source : EntropyVector.Words W) : (gammaNative plan source).isFinite = true :=
  WatermarkBoundedKernel.native_finite _ _

/-- When the actual distinct-query count fits the polynomial budget, the
returned word vector has the complete IID law, derived from whole-word seeds. -/
theorem word_law {Context : Type*} {n W : Nat} (plan : WatermarkDetector.Plan Context n)
    (count_budget : n+1 ≤ W*2) (field_budget : W*2 ≤ BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).law.map (fun source => fun i : Fin (n+1) => (wordVector plan source)[i.val]) =
      (WatermarkEntropy.wordProgram (n+1)).law := by
  have h := BinaryGenerator.tuple_law (points plan) (points_injective plan) count_budget field_budget
  simpa only [wordVector_correct,FinitePolynomial.seedProgram,WatermarkEntropy.wordProgram] using! h

/-- Exact calibration from an actual native polynomial family. No PRF security
or independent-output hypothesis is added to the proved coefficient law. -/
theorem gamma_calibrated {Context : Type*} {n W : Nat} (plan : WatermarkDetector.Plan Context n)
    (count_budget : n+1 ≤ W*2) (field_budget : W*2 ≤ BinaryGenerator.cardinal)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure
      {source | Numeric.IEEE.real (gammaNative plan source) ≤ alpha} ≤ ENNReal.ofReal alpha := by
  have h := WatermarkEntropy.word_program_calibrated plan.pvaluePlan alpha h0 h1
  rw [← word_law plan count_budget field_budget,PMF.toOuterMeasure_map_apply] at h
  exact h

/-- The cached executable counter has the same complete adaptive trace law
through its distinct-query budget. Repeated calls reuse their original word. -/
theorem adaptive_trace_law {W : Nat} (field_budget : W*2 ≤ BinaryGenerator.cardinal)
    {α : Type*} (program : OracleProgram (Fin BinaryGenerator.cardinal) WatermarkScore.Word α)
    (budget : program.Within (W*2)) :
    (EntropyVector.seedProgram W).law.map (fun source => program.trace (NativeEven.counter source)) =
      (OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
        (fun oracle => program.trace oracle) := by
  have he (source : EntropyVector.Words W) : NativeEven.counter source = BinaryGenerator.seededIndex source := by
    funext point
    exact NativeEven.counter_eq source point
  simpa only [he] using! OracleProgram.binary_trace_law W field_budget program budget

end Stochastic.WatermarkPolynomial
