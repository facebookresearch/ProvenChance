-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.ExactLaw
@[expose] public section

namespace Stochastic.Speculative
open MeasureTheory
open scoped BigOperators ENNReal

/-- Exact correction has zero failure mass, including zero-probability draft
branches. This follows from the complete target marginal, without conditioning. -/
theorem Pair.output_none {M : Nat} (pair : Pair M) : pair.outputLaw none = 0 := by
  have h := pair.outputLaw.tsum_coe
  rw [tsum_fintype,Fintype.sum_option] at h
  simp_rw [pair.output_some] at h
  have hp := pair.target.pmf.tsum_coe
  rw [tsum_fintype] at hp
  rw [hp] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (pair.outputLaw.apply_ne_top none) ENNReal.one_ne_top] at hreal
  simp only [ENNReal.toReal_one] at hreal
  have hz : (pair.outputLaw none).toReal=0 := by linarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (pair.outputLaw.apply_ne_top none)

/-- The complete optional output law is the target distribution with a present
result. The theorem does not discard rejected or failed branches. -/
theorem Pair.outputLaw_exact {M : Nat} (pair : Pair M) :
    pair.outputLaw = pair.target.pmf.map some := by
  apply PMF.ext
  intro output
  cases output with
  | none =>
    rw [pair.output_none]
    simp only [PMF.map_apply,reduceCtorEq,ite_false,tsum_zero]
  | some i =>
    rw [pair.output_some,Mass.map_some_apply]

end Stochastic.Speculative
