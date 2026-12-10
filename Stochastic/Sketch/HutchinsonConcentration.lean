-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.HutchinsonExecution
public import Stochastic.Sketch.HutchinsonAlgebra
public import Stochastic.Statistics.IIDAverage
@[expose] public section
namespace Stochastic.Hutchinson
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem nativeValue_L2 {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    MemLp (nativeValue hn A) 2 (EntropyVector.seedProgram 2).law.toMeasure := by
  simpa using nativeValue_memLp hn A 2

theorem nativeValue_measurable {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) : Measurable (nativeValue hn A) := by
  exact Finset.measurable_sum _ (fun p _ =>
    ((RademacherFamily.sign_measurable (Fin.castLE hn p.1)).mul
      (RademacherFamily.sign_measurable (Fin.castLE hn p.2))).const_mul (A p.1 p.2))

theorem variance_energy {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    variance (nativeValue hn A) (EntropyVector.seedProgram 2).law.toMeasure = varianceEnergy A := by
  rw [variance_exact,varianceEnergy_correction]

def estimate {n : Nat} (rows : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (operator : Operator n) (source : EntropyVector.Words (rows*2)) : ℚ :=
  (∑ row : Fin rows, sample hn operator (SeededTrials.blockEquiv rows 2 source row))/(rows : ℚ)

theorem estimate_zero {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (operator : Operator n)
    (source : EntropyVector.Words (0*2)) : estimate 0 hn operator source = 0 := by
  simp [estimate]

theorem measurable_blocks (rows : Nat) : Measurable (SeededTrials.blockEquiv rows 2) := by
  exact measurable_pi_iff.mpr fun row => measurable_pi_iff.mpr fun word =>
    measurable_pi_apply (finProdFinEquiv (row,word))

theorem blocks_measure (rows : Nat) :
    (EntropyVector.seedProgram (rows*2)).law.toMeasure.map (SeededTrials.blockEquiv rows 2) =
      Measure.pi (fun _ : Fin rows => (EntropyVector.seedProgram 2).law.toMeasure) := by
  rw [PMF.toMeasure_map _ _ (measurable_blocks rows),SeededTrials.block_law,Program.law_iid_toMeasure]

noncomputable def realEstimate {n : Nat} (rows : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) (source : EntropyVector.Words (rows*2)) : ℝ :=
  IIDAverage.value rows (nativeValue hn A) (SeededTrials.blockEquiv rows 2 source)

theorem estimate_cast {n : Nat} (rows : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (operator : Operator n) (source : EntropyVector.Words (rows*2)) :
    (estimate rows hn operator source : ℝ) = realEstimate rows hn operator.realMatrix source := by
  unfold estimate realEstimate IIDAverage.value
  push_cast
  simp_rw [sample_cast]
  ring

theorem mean_measurable {n : Nat} (rows : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) : Measurable (IIDAverage.value rows (nativeValue hn A)) := by
  exact (Finset.measurable_sum _ (fun i _ =>
    (nativeValue_measurable hn A).comp (measurable_pi_apply i))).const_mul _

theorem estimate_law {n : Nat} (rows : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (EntropyVector.seedProgram (rows*2)).law.toMeasure.map (realEstimate rows hn A) =
      (Measure.pi (fun _ : Fin rows => (EntropyVector.seedProgram 2).law.toMeasure)).map
        (IIDAverage.value rows (nativeValue hn A)) := by
  change (EntropyVector.seedProgram (rows*2)).law.toMeasure.map
    (IIDAverage.value rows (nativeValue hn A) ∘ SeededTrials.blockEquiv rows 2) = _
  rw [← Measure.map_map (mean_measurable rows hn A) (measurable_blocks rows),blocks_measure]

theorem estimate_unbiased {n : Nat} (rows : Nat) (hrows : 0 < rows)
    (hn : n ≤ BinaryGenerator.cardinal) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ source, realEstimate rows hn A source ∂(EntropyVector.seedProgram (rows*2)).law.toMeasure) =
      Matrix.trace A := by
  have hLp := IIDAverage.memLp (nativeValue_L2 hn A) rows
  have hm : AEStronglyMeasurable (IIDAverage.value rows (nativeValue hn A))
      ((EntropyVector.seedProgram (rows*2)).law.toMeasure.map (SeededTrials.blockEquiv rows 2)) :=
    (blocks_measure rows).symm ▸ hLp.aestronglyMeasurable
  have h := integral_map (measurable_blocks rows).aemeasurable hm
  rw [blocks_measure] at h
  exact h.symm.trans ((IIDAverage.mean (nativeValue_L2 hn A) rows hrows).trans (unbiased hn A))

theorem estimate_variance {n : Nat} (rows : Nat) (hrows : 0 < rows)
    (hn : n ≤ BinaryGenerator.cardinal) (A : Matrix (Fin n) (Fin n) ℝ) :
    variance (realEstimate rows hn A) (EntropyVector.seedProgram (rows*2)).law.toMeasure =
      varianceEnergy A/(rows : ℝ) := by
  have hm : AEMeasurable (IIDAverage.value rows (nativeValue hn A))
      ((EntropyVector.seedProgram (rows*2)).law.toMeasure.map (SeededTrials.blockEquiv rows 2)) :=
    (mean_measurable rows hn A).aemeasurable
  have h := variance_map hm (measurable_blocks rows).aemeasurable
  rw [blocks_measure,IIDAverage.variance (nativeValue_L2 hn A) rows hrows,variance_energy] at h
  exact h.symm

/-- An absolute-error guarantee for the rational output of the actual operator
implementation. Uniform whole source words give independent probe keys. -/
theorem absolute_error {n : Nat} (rows : Nat) (hrows : 0 < rows)
    (hn : n ≤ BinaryGenerator.cardinal) (operator : Operator n)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    (EntropyVector.seedProgram (rows*2)).law.toMeasure {source |
      epsilon ≤ |(estimate rows hn operator source : ℝ)-Matrix.trace operator.realMatrix|} ≤
      ENNReal.ofReal (varianceEnergy operator.realMatrix/((rows : ℝ)*epsilon^2)) := by
  have h := IIDAverage.tail (nativeValue_L2 hn operator.realMatrix) rows hrows epsilon hepsilon
  rw [unbiased,variance_energy] at h
  have habs : Measurable (fun x : ℝ => |x-Matrix.trace operator.realMatrix|) := by
    simpa only [Real.norm_eq_abs,id_eq] using
      (measurable_id.sub_const (Matrix.trace operator.realMatrix)).norm
  have hevent : MeasurableSet {x : ℝ | epsilon ≤ |x-Matrix.trace operator.realMatrix|} :=
    measurableSet_le measurable_const habs
  have hmean : Measurable (realEstimate rows hn operator.realMatrix) :=
    (mean_measurable rows hn operator.realMatrix).comp (measurable_blocks rows)
  have hs := congrArg (fun law : Measure ℝ => law {x | epsilon ≤ |x-Matrix.trace operator.realMatrix|})
    (estimate_law rows hn operator.realMatrix)
  rw [Measure.map_apply hmean hevent,
    Measure.map_apply (mean_measurable rows hn operator.realMatrix) hevent] at hs
  simp only [Set.preimage_ofPred_eq] at hs
  simp_rw [estimate_cast]
  exact hs.le.trans h

/-- Quantified nonuniform-source transfer; no independence of SplitMix words
is inferred from uniform one-word marginals. -/
theorem source_absolute_error {n : Nat} (rows : Nat) (hrows : 0 < rows)
    (hn : n ≤ BinaryGenerator.cardinal) (operator : Operator n)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (source : PMF (EntropyVector.Words (rows*2)))
    (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram (rows*2)).law scale slack) :
    source.toOuterMeasure {words |
      epsilon ≤ |(estimate rows hn operator words : ℝ)-Matrix.trace operator.realMatrix|} ≤
      min 1 (scale*ENNReal.ofReal (varianceEnergy operator.realMatrix/((rows : ℝ)*epsilon^2))+slack) := by
  apply hsource.transfer
  have hs : MeasurableSet {words : EntropyVector.Words (rows*2) |
      epsilon ≤ |(estimate rows hn operator words : ℝ)-Matrix.trace operator.realMatrix|} := by
    simp_rw [estimate_cast]
    have hm : Measurable (realEstimate rows hn operator.realMatrix) :=
      (mean_measurable rows hn operator.realMatrix).comp (measurable_blocks rows)
    apply measurableSet_le measurable_const
    simpa only [Real.norm_eq_abs] using (hm.sub_const (Matrix.trace operator.realMatrix)).norm
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs]
  exact absolute_error rows hrows hn operator epsilon hepsilon

end Stochastic.Hutchinson
