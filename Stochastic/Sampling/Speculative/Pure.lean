-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.DualKey.Source
@[expose] public section

namespace Stochastic.Speculative
open scoped BigOperators

/-- A point mass is returned without querying entropy, including zero fuel.
The proof uses the actual cached integer weights and avoids evaluating a
noncomputable proof-field search for the unique supported index. -/
theorem Mass.pure_sampler {M : Nat} (index : Fin M) (fuel : Nat) :
    (Mass.pure index).sampler fuel=BitProgram.pure (some index) := by
  unfold Mass.sampler
  apply CategoricalDigits.Weights.cachedSampler_pure_of_weight
  rw [CategoricalDigits.RationalWeights.cachedNormalized_correct]
  change (Mass.pure index).rationalWeights.integerWeight index=(Mass.pure index).rationalWeights.integerTotal
  have hi : (Mass.pure index).rationalWeights.values[index.val]=1 := by
    change (Mass.pure index).values[index.val]=1
    simp only [Mass.pure_value,ite_true]
  have ht : (∑ j : Fin M, (Mass.pure index).rationalWeights.values[j.val])=1 :=
    (Mass.pure index).normalized
  have h : ((Mass.pure index).rationalWeights.integerWeight index:ℚ)=
      ((Mass.pure index).rationalWeights.integerTotal:ℚ) := by
    rw [CategoricalDigits.RationalWeights.integerWeight_cast,
      CategoricalDigits.RationalWeights.integerTotal_cast,hi,ht]
  exact_mod_cast h

/-- Equal target and draft distributions accept every supported draft with
no additional entropy, for the actual finite-budget correction program. -/
theorem Pair.correction_equal {M : Nat} (pair : Pair M) (equal : pair.target=pair.draft)
    (draft : Fin M) (supported : 0<pair.draft.values[draft.val]) (fuel : Nat) :
    pair.correction draft fuel=BitProgram.pure (some (outcome draft 0)) := by
  have zero : pair.residualMass=0 := by
    simp only [Pair.residualMass,Pair.acceptance,Pair.overlap,equal,min_self,pair.draft.normalized,sub_self]
  have notPositive : ¬0<pair.residualMass := by rw [zero]; exact lt_irrefl 0
  unfold Pair.correction Pair.conditionalMass
  rw [dite_eq_left supported,dite_eq_right notPositive]
  dsimp only
  rw [Mass.pure_sampler]
  rfl

end Stochastic.Speculative
