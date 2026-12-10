-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.CategoricalBatchLaw
public import Stochastic.Sampling.CategoricalPreparation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace Stochastic.CategoricalDigits

open MeasureTheory
open scoped BigOperators ENNReal

theorem Weights.probability_nonnegative {M : Nat} (data : Weights M) (i : Fin M) :
    0 ≤ data.probability i := by
  unfold Weights.probability
  positivity

theorem Weights.probability_sum {M : Nat} (data : Weights M) : ∑ i, data.probability i = 1 := by
  unfold Weights.probability
  rw [← Finset.sum_div]
  have normalized : (∑ i, (data.weights i : ℝ)) = data.denominator := by
    exact_mod_cast data.normalized
  rw [normalized]
  exact div_self (by exact_mod_cast data.positive.ne')

/-- Product weights are stored as one exact integer categorical distribution.
The index encoding is a computable quotient/remainder bijection. -/
def Weights.tensor {M N : Nat} (left : Weights M) (right : Weights N) : Weights (M*N) where
  weights index := left.weights (finProdFinEquiv.symm index).1 *
    right.weights (finProdFinEquiv.symm index).2
  denominator := left.denominator * right.denominator
  positive := Nat.mul_pos left.positive right.positive
  normalized := by
    rw [← left.normalized, ← right.normalized, Finset.sum_mul_sum]
    exact (Equiv.sum_comp finProdFinEquiv
      (fun index => left.weights (finProdFinEquiv.symm index).1 *
        right.weights (finProdFinEquiv.symm index).2)).symm.trans (by
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type])

theorem Weights.tensor_probability {M N : Nat} (left : Weights M) (right : Weights N)
    (index : Fin (M*N)) :
    (left.tensor right).probability index =
      left.probability (finProdFinEquiv.symm index).1 *
      right.probability (finProdFinEquiv.symm index).2 := by
  unfold Weights.probability Weights.tensor
  push_cast
  exact mul_div_mul_comm _ _ _ _

theorem Weights.tensor_entropy {M N : Nat} (left : Weights M) (right : Weights N) :
    (left.tensor right).entropy = left.entropy + right.entropy := by
  have entropy_form {K : Nat} (data : Weights K) :
      data.entropy = (∑ index, Real.negMulLog (data.probability index)) / Real.log 2 := by
    unfold Weights.entropy Real.negMulLog
    rw [Finset.sum_div]
  rw [entropy_form, ← Equiv.sum_comp finProdFinEquiv]
  simp only [Weights.tensor_probability, Equiv.symm_apply_apply, Real.negMulLog_mul,
    Fintype.sum_prod_type, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [right.probability_sum, left.probability_sum]
  simp only [one_mul]
  rw [add_div, ← entropy_form, ← entropy_form]

def Weights.reindex {M N : Nat} (data : Weights M) (e : Fin M ≃ Fin N) : Weights N where
  weights index := data.weights (e.symm index)
  denominator := data.denominator
  positive := data.positive
  normalized := (Equiv.sum_comp e (fun index => data.weights (e.symm index))).symm.trans (by
    simpa only [Equiv.symm_apply_apply] using data.normalized)

theorem Weights.reindex_probability {M N : Nat} (data : Weights M) (e : Fin M ≃ Fin N)
    (index : Fin N) : (data.reindex e).probability index = data.probability (e.symm index) := rfl

theorem Weights.reindex_entropy {M N : Nat} (data : Weights M) (e : Fin M ≃ Fin N) :
    (data.reindex e).entropy = data.entropy := by
  unfold Weights.entropy
  rw [← Equiv.sum_comp e]
  simp only [Weights.reindex_probability, Equiv.symm_apply_apply]

/-- Cache exact integer weights once before traversing a DDG tree. -/
def Weights.materialized {M : Nat} (data : Weights M) : Weights M :=
  let values := Vector.ofFn data.weights
  { weights := fun i => values[i.val]
    denominator := data.denominator
    positive := data.positive
    normalized := by simpa only [values, Vector.getElem_ofFn] using data.normalized }

theorem Weights.materialized_correct {M : Nat} (data : Weights M) : data.materialized = data := by
  apply weights_ext
  · funext i
    simp only [Weights.materialized, Vector.getElem_ofFn]
  · rfl

theorem Weights.tensor_outcome_law {M N : Nat} (left : Weights M) (right : Weights N)
    (i : Fin M) (j : Fin N) :
    FairBitStream.measure {bits | (left.tensor right).outcome bits =
      some (finProdFinEquiv (i,j))} =
      ENNReal.ofReal (left.probability i) * ENNReal.ofReal (right.probability j) := by
  rw [(left.tensor right).outcome_some_measure, left.tensor_probability]
  simp only [Equiv.symm_apply_apply]
  exact ENNReal.ofReal_mul (left.probability_nonnegative i)

end Stochastic.CategoricalDigits
