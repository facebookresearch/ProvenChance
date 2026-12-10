-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Sampler
public import Stochastic.MCMC.CFTP.StationaryKernel
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators ENNReal

@[simp] theorem Joint.mass_value {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) (i : Fin (A*B)) :
    joint.mass.values[i.val]=joint.weight ((pairEquiv A B).symm i).1 ((pairEquiv A B).symm i).2 := by
  simp only [Joint.mass,Vector.getElem_ofFn]

/-- The DDG pair encoding has exactly the stored joint atom mass. -/
theorem Joint.pmf_apply {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) (pair : Fin A × Fin B) :
    joint.pmf pair=ENNReal.ofReal (joint.weight pair.1 pair.2 : ℝ) := by
  classical
  rw [Joint.pmf,PMF.map_apply,tsum_fintype]
  simp only [Speculative.Mass.pmf_apply,Joint.mass_value]
  calc
    _ = ∑ i : Fin (A*B), (fun ab : Fin A × Fin B =>
        if pair=ab then ENNReal.ofReal (joint.weight ab.1 ab.2 : ℝ) else 0) ((pairEquiv A B).symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : pair=(pairEquiv A B).symm i <;> simp only [h,ite_true,ite_false]
    _ = ∑ ab : Fin A × Fin B, if pair=ab then ENNReal.ofReal (joint.weight ab.1 ab.2 : ℝ) else 0 :=
      Equiv.sum_comp (pairEquiv A B).symm
        (fun ab : Fin A × Fin B => if pair=ab then ENNReal.ofReal (joint.weight ab.1 ab.2 : ℝ) else 0)
    _ = _ := by simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- Both marginal laws are derived from the executable pair encoding. -/
theorem Joint.pmf_first {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) : joint.pmf.map Prod.fst=left.pmf := by
  classical
  have rows : ∀ a : Fin A, (∑ b : Fin B, joint.pmf (a,b))=ENNReal.ofReal (left.values[a.val] : ℝ) := by
    intro a
    simp_rw [Joint.pmf_apply]
    rw [← CFTP.rational_sum_ofReal (joint.weight a) (joint.nonnegative a),joint.first]
  apply PMF.ext
  intro a
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type]
  calc
    _ = ∑ x : Fin A, if a=x then ENNReal.ofReal (left.values[x.val] : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : a=x
      · simp only [h,ite_true,rows]
      · simp only [h,ite_false,Finset.sum_const_zero]
    _ = _ := by simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Speculative.Mass.pmf_apply]

theorem Joint.pmf_second {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) : joint.pmf.map Prod.snd=right.pmf := by
  classical
  have columns : ∀ b : Fin B, (∑ a : Fin A, joint.pmf (a,b))=ENNReal.ofReal (right.values[b.val] : ℝ) := by
    intro b
    simp_rw [Joint.pmf_apply]
    rw [← CFTP.rational_sum_ofReal (fun a => joint.weight a b) (fun a => joint.nonnegative a b),joint.second]
  apply PMF.ext
  intro b
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ y : Fin B, if b=y then ENNReal.ofReal (right.values[y.val] : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : b=y
      · simp only [h,ite_true,columns]
      · simp only [h,ite_false,Finset.sum_const_zero]
    _ = _ := by simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Speculative.Mass.pmf_apply]

end Stochastic.FiniteCoupling
