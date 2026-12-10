-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Midpoint
public import Stochastic.Randomness.FiniteProduct
@[expose] public section
namespace Stochastic.GumbelMidpoint
open MeasureTheory
open scoped BigOperators

def singleWordEquiv : EntropyVector.Words 1 ≃ UInt64 where
  toFun words := words 0
  invFun word _ := word
  left_inv words := by
    funext i
    have same : i=0 := Fin.eq_zero i
    subst i
    rfl
  right_inv _ := rfl

theorem single_word_law : (EntropyVector.seedProgram 1).law.map singleWordEquiv=
    SplitMix.seedProgram.law := by
  ext word
  rw [PairwiseGenerator.map_equiv_apply,EntropyVector.seed_mass,SplitMix.seed_mass,pow_one]

def scalarCode (word : UInt64) : Code := wordCode (fun _ => word)

theorem scalar_code_law : SplitMix.seedProgram.law.map scalarCode=
    (uniformLaw (2^32) (Nat.two_pow_pos 32)) := by
  rw [← single_word_law,PMF.map_comp]
  change (EntropyVector.seedProgram 1).law.map wordCode=_
  rw [word_law,Program.law_uniform]

theorem word_product (n : Nat) : (EntropyVector.seedProgram n).law=
    FiniteProduct.pmf (fun _ : Fin n => SplitMix.seedProgram.law) := by
  ext words
  rw [FiniteProduct.apply_mass]
  exact Program.law_iid_apply n SplitMix.seedProgram words

/-- The actual word decoder preserves the complete independent code vector.
This statement is stronger than uniform marginal words. -/
theorem code_product (n : Nat) :
    (EntropyVector.seedProgram n).law.map (fun words i => scalarCode (words i))=
      FiniteProduct.pmf (fun _ : Fin n => uniformLaw (2^32) (Nat.two_pow_pos 32)) := by
  rw [word_product,FiniteProduct.map_coordinates _ _ (fun _ => Measurable.of_discrete)]
  simp only [scalar_code_law]

end Stochastic.GumbelMidpoint
