-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.PolynomialMedianMean
public import Stochastic.Numeric.PolynomialMedian
public import StochasticTests.PolynomialMedianReference
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
namespace Stochastic.PolynomialMedian.Fixture
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def data : Fin (2^2) → ℚ := fun i => (#v[0,1,-2,5] : Vector ℚ (2^2))[i.val]
def source : EntropyVector.Words 2 := fun i => (#v[0,18446744073709551615] : Vector UInt64 2)[i.val]
def zeroFieldSource : EntropyVector.Words 2 := fun _ => 7046029254386353131

theorem population_checked : populationMean (fun i => (data i : ℝ))=1 := by
  change populationMean (fun i : Fin 4 => ((#v[0,1,-2,5] : Vector ℚ 4)[i.val] : ℝ))=1
  norm_num [populationMean,Fin.sum_univ_succ]

theorem population_variance_checked : populationVariance (fun i => (data i : ℝ))=13/2 := by
  change populationVariance (fun i : Fin 4 => ((#v[0,1,-2,5] : Vector ℚ 4)[i.val] : ℝ))=13/2
  norm_num [populationVariance,populationMean,Fin.sum_univ_succ]

theorem first_key_checked :
    (PolynomialBlocks.materialize 3 1 (by decide) source)[0] 0=9598327326159815587 := by
  with_unfolding_all decide

theorem second_key_checked :
    (PolynomialBlocks.materialize 3 1 (by decide) source)[1] 0=342987194937737526 := by
  with_unfolding_all decide

theorem third_key_checked :
    (PolynomialBlocks.materialize 3 1 (by decide) source)[2] 0=9327307104219080828 := by
  with_unfolding_all decide

theorem first_mean_checked :
    BinaryMean.evaluate 2 MeanOps.rational 8 (by decide)
      data (PolynomialBlocks.materialize 3 1 (by decide) source)[0]=1 := by
  with_unfolding_all decide

theorem third_mean_checked :
    BinaryMean.evaluate 2 MeanOps.rational 8 (by decide)
      data (PolynomialBlocks.materialize 3 1 (by decide) source)[2]=3/2 := by
  with_unfolding_all decide

theorem median_checked : meanEstimate 1 2 8 (by decide) (by decide) data source=1 := by
  have hvalues : (fun row : Fin 3 => BinaryMean.evaluate 2 MeanOps.rational 8 (by decide)
      data (PolynomialBlocks.materialize 3 1 (by decide) source)[row.val])=
      (fun row : Fin 3 => (#v[1,1,3/2] : Vector ℚ 3)[row.val]) := by
    funext row
    fin_cases row <;> with_unfolding_all decide
  unfold meanEstimate evaluate
  dsimp only
  rw [hvalues]
  unfold Statistics.median
  have hlist : (List.ofFn (fun row : Fin 3 => (#v[1,1,3/2] : Vector ℚ 3)[row.val]))=[1,1,3/2] := by
    simp [List.ofFn_succ]
  have hs : ([1,1,3/2] : List ℚ).mergeSort (fun x y => decide (x ≤ y))=[1,1,3/2] := by
    exact List.mergeSort_eq_self (r := fun x y : ℚ => x ≤ y) (by norm_num)
  have hget : ((List.ofFn (fun row : Fin 3 => (#v[1,1,3/2] : Vector ℚ 3)[row.val])).mergeSort
      (fun x y => decide (x ≤ y)))[1]?=some (1 : ℚ) := by
    rw [hlist,hs]
    rfl
  simpa only [List.getElem?_eq_getElem,List.length_mergeSort,List.length_ofFn,
    show (1 : Nat) < 3 by decide,Option.some.injEq] using hget

theorem variance_checked :
    ProbabilityTheory.variance (BinaryMean.evaluate 2 MeanOps.real 256 (by decide)
      (fun i => (data i : ℝ))) BinaryMean.seedLaw=13/512 := by
  rw [BinaryMean.variance 2 (by decide) 256 (by decide) (by decide)]
  with_unfolding_all rw [population_variance_checked]
  norm_num

theorem amplification_checked : LimitedMedian.bound 257 2=4608/66049 := by
  rw [LimitedMedian.bound_eq 257 2 (by decide)]
  norm_num

theorem amplification_nontrivial : LimitedMedian.bound 257 2 < 1/8 := by
  rw [amplification_checked]
  norm_num

theorem four_word_guarantee :
    (EntropyVector.seedProgram 4).law.toMeasure {words |
      (1/2 : ℝ) ≤ |(meanEstimate 128 2 256 (by decide) (by decide) data words : ℝ)-1|} ≤
      ENNReal.ofReal (4608/66049 : ℝ) := by
  have h := mean_ideal_error (W := 4) 128 2 256 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) data (1/2) (by norm_num)
    (by with_unfolding_all rw [population_variance_checked]; norm_num)
  with_unfolding_all norm_num only [population_checked] at h
  with_unfolding_all exact h

theorem degenerate_mean_checked :
    BinaryMean.evaluate 2 MeanOps.rational 8 (by decide) data (fun _ => 7046029254386353131)=0 := by
  with_unfolding_all decide

theorem four_word_guarantee_150 :
    (EntropyVector.seedProgram 4).law.toMeasure {words |
      (1/2 : ℝ) ≤ |(meanEstimate 128 2 150 (by decide) (by decide) data words : ℝ)-1|} ≤
      ENNReal.ofReal (4608/66049 : ℝ) := by
  have h := mean_ideal_error (W := 4) 128 2 150 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) data (1/2) (by norm_num)
    (by with_unfolding_all rw [population_variance_checked]; norm_num)
  with_unfolding_all norm_num only [population_checked] at h
  with_unfolding_all exact h

end Stochastic.PolynomialMedian.Fixture
