-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Projection
@[expose] public section

namespace Stochastic.Speculative
open scoped BigOperators ENNReal

@[simp] theorem outcome_accepted_zero {M : Nat} (draft : Fin M) :
    (outcome draft 0).accepted=true := rfl

@[simp] theorem outcome_accepted_succ {M : Nat} (draft output : Fin M) :
    (outcome draft output.succ).accepted=false := rfl

noncomputable def Pair.acceptanceLaw {M : Nat} (pair : Pair M) : PMF (Option Bool) :=
  pair.exactLaw.map (fun result => result.map Outcome.accepted)

/-- The actually defined correction kernel has maximal-coupling acceptance
mass. The status bit denotes preservation of the generated draft token. -/
theorem Pair.acceptance_atom {M : Nat} (pair : Pair M) :
    pair.acceptanceLaw (some true)=ENNReal.ofReal (pair.acceptance:ℝ) := by
  unfold Pair.acceptanceLaw Pair.exactLaw
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.bind_apply,tsum_fintype,
    PMF.map_apply,Fintype.sum_option,Fin.sum_univ_succ,Option.map_none,Option.map_some,
    reduceCtorEq,ite_false,zero_add,outcome_accepted_zero,outcome_accepted_succ,Option.some.injEq,
    ite_true,Finset.sum_const_zero,add_zero]
  simp_rw [pair.correction_joint_pmf]
  simp only [Fin.cases_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by exact_mod_cast pair.overlap_nonnegative i),← Rat.cast_sum]
  rfl

/-- Acceptance is exactly one minus total variation between the stored target
and draft distributions. -/
theorem Pair.acceptance_maximal {M : Nat} (pair : Pair M) :
    pair.acceptanceLaw (some true)=ENNReal.ofReal ((1-pair.totalVariation:ℚ):ℝ) := by
  rw [pair.acceptance_atom,pair.acceptance_eq_one_sub_tv]

end Stochastic.Speculative
