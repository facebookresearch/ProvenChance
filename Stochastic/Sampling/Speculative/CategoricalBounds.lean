-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.BitProgram
public import Stochastic.Randomness.OptionalDomination
@[expose] public section

namespace Stochastic.CategoricalDigits
open scoped BigOperators ENNReal

theorem Weights.sampler_atom_real_le {M : Nat} (data : Weights M) (fuel : Nat) (i : Fin M) :
    ((BitProgram.program (data.sampler fuel)).law (some i)).toReal ≤ data.probability i := by
  unfold Weights.sampler
  split_ifs with h
  · have hd := ((data.table h).accepted_deficit fuel i).1
    change 0 ≤ data.probability i-((BitProgram.program ((data.table h).sampler fuel)).law (some i)).toReal at hd
    linarith
  · rw [data.pure_probability (data.pureIndex h) (data.pureIndex_weight h)]
    simp only [BitProgram.program,BitProgram.evaluation,Program.map_pure,Program.law_pure,PMF.pure_apply,Option.some.injEq]
    split_ifs <;> norm_num

theorem Weights.sampler_failure_le {M : Nat} (data : Weights M) (fuel : Nat) :
    ((BitProgram.program (data.sampler fuel)).law none).toReal ≤ ((M-1:Nat):ℝ)/2^fuel := by
  unfold Weights.sampler
  split_ifs with h
  · exact (data.table h).failure_bound fuel
  · simp only [BitProgram.program,BitProgram.evaluation,Program.map_pure,Program.law_pure,PMF.pure_apply,reduceCtorEq,ite_false,ENNReal.toReal_zero]
    positivity

end Stochastic.CategoricalDigits

namespace Stochastic.Speculative
open scoped BigOperators ENNReal

theorem Mass.integer_probability {M : Nat} (mass : Mass M) (i : Fin M) :
    mass.rationalWeights.normalized.probability i=(mass.values[i.val]:ℝ) := by
  have h := mass.rationalWeights.normalized_probability i
  change (mass.rationalWeights.normalized.weights i:ℚ)/(mass.rationalWeights.normalized.denominator:ℚ)=
    mass.values[i.val]/(∑ j : Fin M, mass.values[j.val]) at h
  rw [mass.normalized,div_one] at h
  have hc := congrArg (fun q : ℚ => (q:ℝ)) h
  simpa only [CategoricalDigits.Weights.probability,Rat.cast_div,Rat.cast_natCast] using! hc

theorem Mass.sampler_atom_le {M : Nat} (mass : Mass M) (fuel : Nat) (i : Fin M) :
    (BitProgram.program (mass.sampler fuel)).law (some i) ≤ mass.pmf i := by
  rw [Mass.sampler,CategoricalDigits.Weights.cachedSampler_correct,
    CategoricalDigits.RationalWeights.cachedNormalized_correct,Mass.pmf_apply,
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mass.integer_probability]
  exact mass.rationalWeights.normalized.sampler_atom_real_le fuel i

theorem Mass.sampler_failure_le {M : Nat} (mass : Mass M) (fuel : Nat) :
    (BitProgram.program (mass.sampler fuel)).law none ≤ ENNReal.ofReal (((M-1:Nat):ℝ)/2^fuel) := by
  rw [Mass.sampler,CategoricalDigits.Weights.cachedSampler_correct,
    CategoricalDigits.RationalWeights.cachedNormalized_correct,← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (mass.rationalWeights.normalized.sampler_failure_le fuel)

theorem Mass.sampler_approx {M : Nat} (mass : Mass M) (fuel : Nat) :
    LawApproximation (BitProgram.program (mass.sampler fuel)).law (mass.pmf.map some) 1
      (ENNReal.ofReal (((M-1:Nat):ℝ)/2^fuel)) := by
  apply LawApproximation.optional_domination
  · intro i
    rw [Mass.map_some_apply]
    exact mass.sampler_atom_le fuel i
  · exact mass.sampler_failure_le fuel

end Stochastic.Speculative
