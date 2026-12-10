-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Kernel
public import Stochastic.Sampling.Gumbel.Prepared
@[expose] public section
namespace Stochastic.GumbelMidpoint
open Set MeasureTheory
open scoped BigOperators

theorem Profile.coordinate_error {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    cdfError (profile.scaled i)≤(1099 : ℚ)/2^53+1/2^33 := by
  have bounded := profile.scaled_bound i
  unfold cdfError scoreError
  norm_num at bounded ⊢
  linarith

theorem Profile.error_budget {n : Nat} (profile : Profile n) :
    errorBudget profile.scaled≤(1 : ℚ)/50000 := by
  have sum_bound := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => profile.coordinate_error i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum_bound
  have count : ((n+1 : Nat) : ℚ)≤150000 := by exact_mod_cast profile.entries_limit
  have total : (∑ i,cdfError (profile.scaled i))≤(1 : ℚ)/50000 := by
    norm_num at sum_bound count
    nlinarith
  exact (min_le_right _ _).trans total

theorem Profile.output_event_bound {n : Nat} (profile : Profile n) (labels : Set (Fin (n+1))) :
    |(kernel profile.scaled).law.toMeasure.real labels-
      ((Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose).real labels|≤
      (errorBudget profile.scaled : ℝ) :=
  Stochastic.GumbelMidpoint.output_event_bound profile.scaled profile.scaled_finite profile.real_bound labels

theorem Profile.softmax_error {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    |(kernel profile.scaled).law.toMeasure.real {i}-
      Real.exp (Numeric.IEEE.real (profile.scaled i))/(∑ j,Real.exp (Numeric.IEEE.real (profile.scaled j)))|≤
      (errorBudget profile.scaled : ℝ) := by
  have h := profile.output_event_bound {i}
  rwa [GumbelIdeal.softmax_mass] at h

end Stochastic.GumbelMidpoint
