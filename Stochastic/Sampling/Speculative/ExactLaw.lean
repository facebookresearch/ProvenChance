-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.BitProgram
@[expose] public section

namespace Stochastic.Speculative
open MeasureTheory
open scoped BigOperators ENNReal

noncomputable def Pair.exactLaw {M : Nat} (pair : Pair M) : PMF (Option (Outcome M)) :=
  pair.draft.pmf.bind (fun draft => (pair.correctionPMF draft).map
    (fun slot => slot.map (outcome draft)))

noncomputable def Pair.outputLaw {M : Nat} (pair : Pair M) : PMF (Option (Fin M)) :=
  pair.exactLaw.map (fun result => result.map Outcome.output)

theorem Pair.conditional_probability_nonnegative {M : Nat} (pair : Pair M) (i : Fin M)
    (slot : Fin (M+1)) : 0 ≤ pair.conditionalProbability i slot := by
  unfold Pair.conditionalProbability
  cases h : pair.conditionalMass i with
  | none => exact le_rfl
  | some mass => exact mass.nonnegative slot

/-- A conditional outcome's unconditional atom mass is exactly the rational
maximal-coupling mass, after the PMF and native normalization interpretation. -/
theorem Pair.correction_joint_pmf {M : Nat} (pair : Pair M) (i : Fin M) (slot : Fin (M+1)) :
    pair.draft.pmf i*pair.correctionPMF i (some slot) =
      ENNReal.ofReal ((Fin.cases (pair.overlap i) (fun j => pair.rejectedJoint i j) slot : ℚ):ℝ) := by
  rw [Mass.pmf_apply,pair.correction_some,← ENNReal.ofReal_mul (by exact_mod_cast pair.draft.nonnegative i)]
  rw [← Rat.cast_mul,pair.conditional_joint]

/-- Projecting correction outcomes includes acceptance on the draft diagonal
and the residual rejection column. No conditioning on accepted execution. -/
theorem Pair.output_some {M : Nat} (pair : Pair M) (j : Fin M) :
    pair.outputLaw (some j) = pair.target.pmf j := by
  have decomposition : pair.outputLaw (some j) =
      (∑ i : Fin M, if j=i then pair.draft.pmf i*pair.correctionPMF i (some 0) else 0)+
        ∑ i : Fin M, pair.draft.pmf i*pair.correctionPMF i (some j.succ) := by
    unfold Pair.outputLaw Pair.exactLaw
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.bind_apply,tsum_fintype]
    simp only [PMF.map_apply,tsum_fintype,Fintype.sum_option,Fin.sum_univ_succ,
      Option.map_none,Option.map_some,reduceCtorEq,ite_false,zero_add,outcome_output_zero,
      outcome_output_succ,Option.some.injEq]
    dsimp +instances only [outcome,Fin.cases_zero,Fin.cases_succ]
    simp only [mul_add,Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : j=i
      · rw [ite_eq_left hi,ite_eq_left hi]
      · rw [ite_eq_right hi,ite_eq_right hi,mul_zero]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ j)]
  rw [decomposition]
  simp_rw [pair.correction_joint_pmf]
  simp only [Fin.cases_zero,Fin.cases_succ,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by exact_mod_cast pair.rejectedJoint_nonnegative i j),
    ← ENNReal.ofReal_add (by exact_mod_cast pair.overlap_nonnegative j)
      (by exact_mod_cast Finset.sum_nonneg (fun i _ => pair.rejectedJoint_nonnegative i j)),
    ← Rat.cast_sum,← Rat.cast_add,pair.target_marginal,Mass.pmf_apply]

end Stochastic.Speculative
