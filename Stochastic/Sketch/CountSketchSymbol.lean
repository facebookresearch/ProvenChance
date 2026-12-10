-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.HashBucket
public import Mathlib.Probability.Independence.Integration
@[expose] public section
namespace Stochastic.CountSketch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def symbolEquiv (b : Nat) : Fin (2^(b+1)) ≃ (Fin (2^b) × Fin 2) :=
  (finCongr (pow_succ 2 b)).trans finProdFinEquiv.symm

def symbol (b : Nat) (index : Fin BinaryGenerator.cardinal) : Fin (2^b) × Fin 2 :=
  symbolEquiv b (HashBucket.lowTicket (b+1) index)

theorem uniform_symbol (b : Nat) (hb : b < 32) :
    (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.map (symbol b) =
      (Program.pair (Program.uniform (2^b) (Nat.two_pow_pos b)) (Program.uniform 2 (by decide))).law := by
  change (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.map
    (symbolEquiv b ∘ HashBucket.lowTicket (b+1)) = _
  rw [← PMF.map_comp,HashBucket.lowTicket_law (b+1) (by omega),Program.law_uniform]
  ext pair
  rcases pair with ⟨index,digit⟩
  rw [PairwiseGenerator.map_equiv_apply,Program.law_pair_apply,Program.law_uniform,Program.law_uniform,
    uniformLaw_apply,uniformLaw_apply,uniformLaw_apply]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  exact ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num))

def digitSign (digit : Fin 2) : ℝ := if digit.val=0 then 1 else -1

theorem digitSign_sq (digit : Fin 2) : digitSign digit^2=1 := by
  fin_cases digit <;> norm_num [digitSign]

theorem digitSign_mean : (∫ digit, digitSign digit ∂(uniformLaw 2 (by decide)).toMeasure)=0 := by
  rw [PMF.integral_eq_sum]
  norm_num [uniformLaw_apply,Fin.sum_univ_two,digitSign]

def bucket (b : Nat) (index : Fin BinaryGenerator.cardinal) : Fin (2^b) := (symbol b index).1

def signed (b : Nat) (index : Fin BinaryGenerator.cardinal) : ℝ := digitSign (symbol b index).2

def cell (b : Nat) (k : Fin (2^b)) (index : Fin BinaryGenerator.cardinal) : ℝ :=
  (if bucket b index=k then 1 else 0)*signed b index

end Stochastic.CountSketch
