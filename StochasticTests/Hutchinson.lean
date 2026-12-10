-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.HutchinsonConcentration
public import Stochastic.Sketch.HutchinsonOperator
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
namespace Stochastic.Hutchinson.Fixture
open scoped BigOperators

def rows : Vector (List (Fin 3 × ℚ)) 3 :=
  #v[[(0,3),(1,2),(2,-1)],[(0,5),(1,0),(2,4)],[(0,7),(1,-3),(2,9)]]

def operator : Operator 3 := Operator.sparse rows

def source : EntropyVector.Words 2 := fun _ => 0

theorem dimension : 3 ≤ BinaryGenerator.cardinal := by decide

theorem output_checked : sample dimension operator source = 10 := by with_unfolding_all decide

theorem iterated_output_checked : sample dimension (operator.iterated 3) source = 495 := by
  with_unfolding_all decide

def batchSource : EntropyVector.Words (3*2) := fun i =>
  (#[0,0,18446744073709551615,81985529216486895,18364758544493064720,81985529216486895] : Array UInt64)[i.val]!

theorem batch_output_checked : estimate 3 dimension operator batchSource = 16 := by
  with_unfolding_all decide

theorem trace_checked : Matrix.trace operator.realMatrix = 12 := by
  norm_num [Operator.realMatrix,operator,Operator.sparse,sparseEntry,rows,
    Matrix.trace,Matrix.diag_apply,Fin.sum_univ_succ]

theorem variance_checked : varianceEnergy operator.realMatrix = 86 := by
  norm_num [varianceEnergy,Operator.realMatrix,operator,Operator.sparse,sparseEntry,rows,
    Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem unbiased_checked :
    (∫ words, nativeValue dimension operator.realMatrix words
      ∂(EntropyVector.seedProgram 2).law.toMeasure) = 12 := by
  rw [unbiased,trace_checked]

theorem exact_variance_checked :
    ProbabilityTheory.variance (nativeValue dimension operator.realMatrix)
      (EntropyVector.seedProgram 2).law.toMeasure = 86 := by
  rw [variance_energy,variance_checked]

theorem batch_variance_checked :
    ProbabilityTheory.variance (realEstimate 3 dimension operator.realMatrix)
      (EntropyVector.seedProgram (3*2)).law.toMeasure = 86/3 := by
  rw [estimate_variance 3 (by decide),variance_checked]
  norm_num

end Stochastic.Hutchinson.Fixture
