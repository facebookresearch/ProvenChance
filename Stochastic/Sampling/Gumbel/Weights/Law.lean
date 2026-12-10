-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Weights.CDF
public import Stochastic.Sampling.Speculative.Float
@[expose] public section
namespace Stochastic.GumbelWeights
open Set MeasureTheory
open scoped ENNReal BigOperators

theorem Profile.ideal_draft_law {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) :
    idealOutput profile=plan.pair.draft.pmf.toMeasure := by
  apply ext_iff_measureReal_singleton.mpr
  intro i
  rw [idealOutput,GumbelIdeal.softmax_mass,Real.exp_log (profile.positive i)]
  have total : (∑ j : Fin (n+1),Real.exp (Real.log (Numeric.IEEE.real profile.weights[j.val])))=
      ∑ j : Fin (n+1),Numeric.IEEE.real profile.weights[j.val] :=
    Finset.sum_congr rfl (fun j _ => Real.exp_log (profile.positive j))
  rw [total,measureReal_def,PMF.toMeasure_apply_singleton,Speculative.Mass.pmf_apply]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (plan.pair.draft.nonnegative i))]
  · exact (plan.draft_mass i).symm
  · exact measurableSet_singleton i

theorem Profile.coordinate_error_bound {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    coordinateError profile i≤(143 : ℚ)/2^53+1/2^33 := by
  have bound : |Numeric.IEEE.observed (profile.logits i)|≤(34 : ℚ) := by
    have h := profile.logits_bound i
    rw [← Numeric.IEEE.observed_cast] at h
    exact_mod_cast h
  unfold coordinateError GumbelMidpoint.cdfError GumbelMidpoint.scoreError
  norm_num at bound ⊢
  linarith

theorem Profile.error_budget_bound {n : Nat} (profile : Profile n) :
    errorBudget profile≤(1 : ℚ)/50000 := by
  have sum_bound := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => profile.coordinate_error_bound i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum_bound
  have count : ((n+1 : Nat) : ℚ)≤150000 := by exact_mod_cast profile.entries_limit
  have total : (∑ i,coordinateError profile i)≤(1 : ℚ)/50000 := by
    norm_num at sum_bound count
    nlinarith
  exact (min_le_right _ _).trans total

end Stochastic.GumbelWeights
