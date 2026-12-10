-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalFloat

@[expose] public section
namespace Stochastic.CategoricalDigits
open scoped BigOperators

/-- Equality of integer distributions ignores only proof fields. -/
theorem weights_ext {M : Nat} {left right : Weights M}
    (hw : left.weights=right.weights) (hN : left.denominator=right.denominator) : left=right := by
  cases left
  cases right
  cases hw
  cases hN
  rfl

/-- Eager preparation computes the common denominator once and stores all
integer weights in one vector before the first entropy request. -/
def RationalWeights.cachedNormalized {M : Nat} (data : RationalWeights M) : Weights M :=
  let common := data.commonDenominator
  let values := data.values.map (fun q => q.num.toNat*(common/q.den))
  let total := ∑ i : Fin M, values[i.val]
  have hw : ∀ i : Fin M, values[i.val]=data.integerWeight i := by
    intro i
    simp only [values,Vector.getElem_map,RationalWeights.integerWeight,common]
  have hN : total=data.integerTotal := by
    unfold total RationalWeights.integerTotal
    simp_rw [hw]
  { weights := fun i => values[i.val]
    denominator := total
    positive := hN ▸ data.integerTotal_positive
    normalized := rfl }

theorem RationalWeights.cachedNormalized_correct {M : Nat} (data : RationalWeights M) :
    data.cachedNormalized=data.normalized := by
  apply weights_ext
  · funext i
    simp only [RationalWeights.cachedNormalized,RationalWeights.normalized,Vector.getElem_map,
      RationalWeights.integerWeight]
  · simp only [RationalWeights.cachedNormalized,RationalWeights.normalized,Vector.getElem_map,
      RationalWeights.integerTotal,RationalWeights.integerWeight]

end Stochastic.CategoricalDigits
