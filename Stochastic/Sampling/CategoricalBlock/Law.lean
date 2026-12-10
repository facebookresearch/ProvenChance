-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.CategoricalBlock.Tensor

@[expose] public section

namespace Stochastic.CategoricalDigits

open MeasureTheory
open scoped BigOperators ENNReal

def indexCast {M N : Nat} (h : M = N) : Fin M ≃ Fin N where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

def blockIndex (M : Nat) : (n : Nat) → (Fin n → Fin M) ≃ Fin (M^n)
  | 0 => (show (Fin 0 → Fin M) ≃ Fin 1 from Equiv.ofUnique _ _)
  | n+1 => (Fin.succFunEquiv (Fin M) n).trans
      ((Equiv.prodCongr (blockIndex M n) (Equiv.refl (Fin M))).trans
        (finProdFinEquiv.trans (indexCast (Nat.pow_succ M n).symm)))

def Weights.unit : Weights 1 where
  weights _ := 1
  denominator := 1
  positive := by decide
  normalized := by simp

def Weights.block {M : Nat} (data : Weights M) : (n : Nat) → Weights (M^n)
  | 0 => Weights.unit
  | n+1 => ((data.block n).tensor data).reindex (indexCast (Nat.pow_succ M n).symm)

theorem Weights.unit_entropy : Weights.unit.entropy = 0 := by
  exact Weights.unit.pure_entropy 0 rfl

theorem Weights.block_entropy {M : Nat} (data : Weights M) (n : Nat) :
    (data.block n).entropy = (n : ℝ) * data.entropy := by
  induction n with
  | zero =>
    rw [Weights.block, Nat.cast_zero, zero_mul]
    exact Weights.unit_entropy
  | succ n ih =>
    rw [Weights.block, Weights.reindex_entropy, Weights.tensor_entropy, ih]
    push_cast
    ring

theorem Weights.block_probability {M : Nat} (data : Weights M) (n : Nat) (values : Fin n → Fin M) :
    (data.block n).probability (blockIndex M n values) = ∏ j, data.probability (values j) := by
  induction n with
  | zero =>
    change Weights.unit.probability _ = _
    simp only [Weights.probability, Weights.unit, Nat.cast_one, div_self one_ne_zero,
      Finset.prod_empty, Finset.univ_eq_empty]
  | succ n ih =>
    rw [Weights.block, Weights.reindex_probability]
    change ((data.block n).tensor data).probability
      (finProdFinEquiv ((blockIndex M n) ((Fin.succFunEquiv (Fin M) n values).1),
        (Fin.succFunEquiv (Fin M) n values).2)) = _
    rw [Weights.tensor_probability]
    simp only [Equiv.symm_apply_apply]
    rw [ih]
    simp only [Fin.succFunEquiv_apply]
    rw [Fin.prod_univ_castSucc]
    rfl

/-- The code samples one joint DDG leaf, then decodes every coordinate.
It is a different sampler from sequentially resetting a categorical DDG. -/
noncomputable def Weights.blockOutcome {M : Nat} (data : Weights M) (n : Nat) (bits : Nat → Bool) :
    Option (Fin n → Fin M) := ((data.block n).outcome bits).map (blockIndex M n).symm

theorem Weights.block_outcome_exact {M : Nat} (data : Weights M) (n : Nat) (values : Fin n → Fin M) :
    FairBitStream.measure {bits | data.blockOutcome n bits = some values} =
      ENNReal.ofReal (∏ j, data.probability (values j)) := by
  have event : {bits | data.blockOutcome n bits = some values} =
      {bits | (data.block n).outcome bits = some (blockIndex M n values)} := by
    ext bits
    unfold Weights.blockOutcome
    cases h : (data.block n).outcome bits with
    | none => simp [h]
    | some value =>
      simp only [h, Option.map_some, Option.some.injEq, Set.mem_ofPred_eq]
      exact (blockIndex M n).symm_apply_eq
  rw [event, (data.block n).outcome_some_measure, data.block_probability]

theorem Weights.block_amortized_entropy {M : Nat} (data : Weights M) (n : Nat) (hn : 0 < n) :
    data.entropy ≤ (∫⁻ bits, (data.block n).streamCost bits ∂FairBitStream.measure).toReal / n ∧
      (∫⁻ bits, (data.block n).streamCost bits ∂FairBitStream.measure).toReal / n <
        data.entropy + 2 / n := by
  have positive : (0 : ℝ) < n := by exact_mod_cast hn
  have bounds := (data.block n).stream_cost_entropy_window
  rw [data.block_entropy] at bounds
  constructor
  · exact (le_div_iff₀ positive).mpr (by simpa only [mul_comm] using bounds.1)
  · apply (div_lt_iff₀ positive).mpr
    rw [add_mul, div_mul_cancel₀ _ positive.ne']
    simpa only [mul_comm] using bounds.2

theorem Weights.block_redundancy {M : Nat} (data : Weights M) (n : Nat) (hn : 0 < n)
    (epsilon : ℝ) (hbudget : 2 / (n : ℝ) ≤ epsilon) :
    (∫⁻ bits, (data.block n).streamCost bits ∂FairBitStream.measure).toReal / n <
      data.entropy + epsilon :=
  lt_of_lt_of_le (data.block_amortized_entropy n hn).2 (add_le_add_right hbudget _)

end Stochastic.CategoricalDigits
