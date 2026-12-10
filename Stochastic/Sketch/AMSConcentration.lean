-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sketch.AMS
public import Stochastic.Statistics.IIDAverage

@[expose] public section

/-! Variance and relative-error guarantees for the executed AMS sketch.
The reference product law is derived from the complete native word blocks.
The estimator uses exact integer/rational arithmetic and has no numerical
or seed-decoding rejection. Nonideal source laws have an all-event transfer.
-/

namespace Stochastic.AMS

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem squared_memLp (data : List Key) :
    MemLp (squaredProjection data) 2 (EntropyVector.seedProgram 2).law.toMeasure := by
  have hm : AEStronglyMeasurable (squaredProjection data)
      (EntropyVector.seedProgram 2).law.toMeasure := (projection_measurable data).pow_const 2 |>.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  have h := MomentPolynomial.power_integrable (projection_memLp data 4) (by decide : 4 ≤ 4)
  simpa only [squaredProjection,← pow_mul,show (2 : Nat)*2 = 4 by decide] using h

theorem variance_exact (data : List Key) :
    variance (squaredProjection data) (EntropyVector.seedProgram 2).law.toMeasure =
      2*(target data)^2-2*∑ key : Key, frequency data key^4 := by
  rw [variance_eq_sub (squared_memLp data)]
  change (∫ source, ((projection data source : ℝ)^2)^2 ∂(EntropyVector.seedProgram 2).law.toMeasure)-
    (∫ source, squaredProjection data source ∂(EntropyVector.seedProgram 2).law.toMeasure)^2 = _
  rw [unbiased]
  simp only [← pow_mul,show (2 : Nat)*2 = 4 by decide]
  rw [projection_fourth]
  ring

theorem variance_bound (data : List Key) :
    variance (squaredProjection data) (EntropyVector.seedProgram 2).law.toMeasure ≤ 2*(target data)^2 := by
  rw [variance_exact]
  have h : 0 ≤ ∑ key : Key, frequency data key^4 := Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

theorem target_positive (data : List Key) (hdata : data ≠ []) : 0 < target data := by
  cases data with
  | nil => exact (hdata rfl).elim
  | cons head tail =>
    have hf : 0 < frequency (head::tail) head := by
      simp only [frequency,List.count_cons_self,Nat.cast_add,Nat.cast_one]
      positivity
    exact (sq_pos_of_pos hf).trans_le
      (Finset.single_le_sum (fun key _ => sq_nonneg (frequency (head::tail) key)) (Finset.mem_univ head))

theorem measurable_blocks (rows : Nat) : Measurable (SeededTrials.blockEquiv rows 2) := by
  exact measurable_pi_iff.mpr fun row => measurable_pi_iff.mpr fun word =>
    measurable_pi_apply (finProdFinEquiv (row,word))

theorem blocks_measure (rows : Nat) :
    (EntropyVector.seedProgram (rows*2)).law.toMeasure.map (SeededTrials.blockEquiv rows 2) =
      Measure.pi (fun _ : Fin rows => (EntropyVector.seedProgram 2).law.toMeasure) := by
  rw [PMF.toMeasure_map _ _ (measurable_blocks rows),SeededTrials.block_law,Program.law_iid_toMeasure]

noncomputable def realEstimate (rows : Nat) (data : List Key)
    (source : EntropyVector.Words (rows*2)) : ℝ :=
  IIDAverage.value rows (squaredProjection data) (SeededTrials.blockEquiv rows 2 source)

theorem estimate_cast (rows : Nat) (data : List Key) (source : EntropyVector.Words (rows*2)) :
    (estimate rows data source : ℝ) = realEstimate rows data source := by
  unfold estimate fromAccumulators realEstimate IIDAverage.value
  push_cast
  simp_rw [streaming_projection]
  simp only [squaredProjection]
  ring

theorem mean_measurable (rows : Nat) (data : List Key) :
    Measurable (IIDAverage.value rows (squaredProjection data)) := by
  have hs : Measurable (squaredProjection data) := (projection_measurable data).pow_const 2
  exact (Finset.measurable_sum _ (fun i _ => hs.comp (measurable_pi_apply i))).const_mul _

theorem estimate_law (rows : Nat) (data : List Key) :
    (EntropyVector.seedProgram (rows*2)).law.toMeasure.map (realEstimate rows data) =
      (Measure.pi (fun _ : Fin rows => (EntropyVector.seedProgram 2).law.toMeasure)).map
        (IIDAverage.value rows (squaredProjection data)) := by
  change (EntropyVector.seedProgram (rows*2)).law.toMeasure.map
    (IIDAverage.value rows (squaredProjection data) ∘ SeededTrials.blockEquiv rows 2) = _
  rw [← Measure.map_map (mean_measurable rows data) (measurable_blocks rows),blocks_measure]

theorem estimate_unbiased (rows : Nat) (hrows : 0 < rows) (data : List Key) :
    (∫ source, realEstimate rows data source ∂(EntropyVector.seedProgram (rows*2)).law.toMeasure) =
      target data := by
  have hLp := IIDAverage.memLp (squared_memLp data) rows
  have hm : AEStronglyMeasurable (IIDAverage.value rows (squaredProjection data))
      ((EntropyVector.seedProgram (rows*2)).law.toMeasure.map (SeededTrials.blockEquiv rows 2)) :=
    (blocks_measure rows).symm ▸ hLp.aestronglyMeasurable
  have h := integral_map (measurable_blocks rows).aemeasurable hm
  rw [blocks_measure] at h
  exact h.symm.trans ((IIDAverage.mean (squared_memLp data) rows hrows).trans (unbiased data))

theorem estimate_variance (rows : Nat) (hrows : 0 < rows) (data : List Key) :
    variance (realEstimate rows data) (EntropyVector.seedProgram (rows*2)).law.toMeasure =
      (2*(target data)^2-2*∑ key : Key, frequency data key^4)/(rows : ℝ) := by
  have hm : AEMeasurable (IIDAverage.value rows (squaredProjection data))
      ((EntropyVector.seedProgram (rows*2)).law.toMeasure.map (SeededTrials.blockEquiv rows 2)) :=
    (mean_measurable rows data).aemeasurable
  have h := variance_map hm (measurable_blocks rows).aemeasurable
  rw [blocks_measure,IIDAverage.variance (squared_memLp data) rows hrows,variance_exact] at h
  exact h.symm

/-- Relative-error control for the rational output of the actual stream
implementation, with two complete source words per independent sketch row. -/
theorem relative_error (rows : Nat) (hrows : 0 < rows) (data : List Key) (hdata : data ≠ [])
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    (EntropyVector.seedProgram (rows*2)).law.toMeasure {source |
      epsilon*target data ≤ |(estimate rows data source : ℝ)-target data|} ≤
      ENNReal.ofReal (2/((rows : ℝ)*epsilon^2)) := by
  have htarget := target_positive data hdata
  have ht := mul_pos hepsilon htarget
  have h := IIDAverage.tail (squared_memLp data) rows hrows (epsilon*target data) ht
  rw [unbiased] at h
  have hratio : variance (squaredProjection data) (EntropyVector.seedProgram 2).law.toMeasure/
      ((rows : ℝ)*(epsilon*target data)^2) ≤ 2/((rows : ℝ)*epsilon^2) := by
    apply (div_le_div_of_nonneg_right (variance_bound data) (by positivity)).trans
    have hn : (rows : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrows.ne'
    have he : epsilon ≠ 0 := hepsilon.ne'
    have hf : target data ≠ 0 := htarget.ne'
    field_simp
    norm_num
  have htail := h.trans (ENNReal.ofReal_le_ofReal hratio)
  have habs : Measurable (fun x : ℝ => |x-target data|) := by
    simpa only [Real.norm_eq_abs,id_eq] using (measurable_id.sub_const (target data)).norm
  have hevent : MeasurableSet {x : ℝ | epsilon*target data ≤ |x-target data|} :=
    measurableSet_le measurable_const habs
  have hmean : Measurable (realEstimate rows data) :=
    (mean_measurable rows data).comp (measurable_blocks rows)
  have hs := congrArg (fun law : Measure ℝ => law {x | epsilon*target data ≤ |x-target data|})
    (estimate_law rows data)
  rw [Measure.map_apply hmean hevent,Measure.map_apply (mean_measurable rows data) hevent] at hs
  simp only [Set.preimage_ofPred_eq] at hs
  simp_rw [estimate_cast]
  exact hs.le.trans htail

theorem source_relative_error (rows : Nat) (hrows : 0 < rows) (data : List Key) (hdata : data ≠ [])
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (source : PMF (EntropyVector.Words (rows*2)))
    (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram (rows*2)).law scale slack) :
    source.toOuterMeasure {words | epsilon*target data ≤ |(estimate rows data words : ℝ)-target data|} ≤
      min 1 (scale*ENNReal.ofReal (2/((rows : ℝ)*epsilon^2))+slack) := by
  apply hsource.transfer
  have hs : MeasurableSet {words : EntropyVector.Words (rows*2) |
      epsilon*target data ≤ |(estimate rows data words : ℝ)-target data|} := by
    simp_rw [estimate_cast]
    have hm : Measurable (realEstimate rows data) :=
      (mean_measurable rows data).comp (measurable_blocks rows)
    apply measurableSet_le measurable_const
    simpa only [Real.norm_eq_abs] using (hm.sub_const (target data)).norm
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs]
  exact relative_error rows hrows data hdata epsilon hepsilon

end Stochastic.AMS
