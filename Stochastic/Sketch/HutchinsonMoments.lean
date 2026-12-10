-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.RademacherFamily
public import Mathlib.LinearAlgebra.Matrix.Trace
@[expose] public section
namespace Stochastic.Hutchinson
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def pairTerm {n : Nat} (i j : Fin n) : MomentPolynomial.Monomial (Fin n) :=
  (MomentPolynomial.Monomial.linear i 1).mul (MomentPolynomial.Monomial.linear j 1)

theorem pairTerm_degree {n : Nat} (i j : Fin n) : (pairTerm i j).degree = 2 := by
  simp only [pairTerm,MomentPolynomial.Monomial.mul_degree,MomentPolynomial.Monomial.linear_degree]

theorem pairTerm_value {n : Nat} {Ω : Type*} (i j : Fin n) (X : Fin n → Ω → ℝ) :
    (pairTerm i j).value X = fun omega => X i omega*X j omega := by
  simp only [pairTerm,MomentPolynomial.Monomial.mul_value,MomentPolynomial.Monomial.linear_value,one_mul]
  rfl

theorem native_pair_integral {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (i j : Fin n) :
    (∫ source, RademacherFamily.signs hn i source*RademacherFamily.signs hn j source
      ∂(EntropyVector.seedProgram 2).law.toMeasure) = if i=j then 1 else 0 := by
  have hdegree : (pairTerm i j).degree ≤ 4 := by rw [pairTerm_degree]; decide
  have h := (pairTerm i j).integral (RademacherFamily.limited_independent hn) hdegree
    (fun a _ => RademacherFamily.sign_memLp (Fin.castLE hn a) 4)
  rw [pairTerm_value] at h
  rw [h]
  by_cases hij : i=j
  · subst j
    norm_num [MomentPolynomial.Monomial.independentMoment,pairTerm,
      MomentPolynomial.Monomial.mul,MomentPolynomial.Monomial.fullExponent,
      MomentPolynomial.Monomial.linear,RademacherFamily.signs,RademacherFamily.sign_moment,
      Rademacher.coin_expect,Rademacher.sign]
  · norm_num [MomentPolynomial.Monomial.independentMoment,pairTerm,
      MomentPolynomial.Monomial.mul,MomentPolynomial.Monomial.fullExponent,
      MomentPolynomial.Monomial.linear,hij,Ne.symm hij,RademacherFamily.signs,
      RademacherFamily.sign_moment,Rademacher.coin_expect,Rademacher.sign]

noncomputable def fourTerm {n : Nat} (i j k l : Fin n) : MomentPolynomial.Monomial (Fin n) :=
  (pairTerm i j).mul (pairTerm k l)

theorem fourTerm_degree {n : Nat} (i j k l : Fin n) : (fourTerm i j k l).degree = 4 := by
  simp only [fourTerm,MomentPolynomial.Monomial.mul_degree,pairTerm_degree]

theorem fourTerm_value {n : Nat} {Ω : Type*} (i j k l : Fin n) (X : Fin n → Ω → ℝ) :
    (fourTerm i j k l).value X = fun omega => (X i omega*X j omega)*(X k omega*X l omega) := by
  simp only [fourTerm,MomentPolynomial.Monomial.mul_value,pairTerm_value]
  rfl

theorem native_four_integral {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (i j k l : Fin n) :
    (∫ source, (RademacherFamily.signs hn i source*RademacherFamily.signs hn j source)*
      (RademacherFamily.signs hn k source*RademacherFamily.signs hn l source)
      ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      (if i=j ∧ k=l then 1 else 0)+(if i=k ∧ j=l then 1 else 0)+
      (if i=l ∧ j=k then 1 else 0)-2*(if i=j ∧ j=k ∧ k=l then 1 else 0) := by
  have hdegree : (fourTerm i j k l).degree ≤ 4 := by rw [fourTerm_degree]
  have h := (fourTerm i j k l).integral (RademacherFamily.limited_independent hn) hdegree
    (fun a _ => RademacherFamily.sign_memLp (Fin.castLE hn a) 4)
  rw [fourTerm_value] at h
  rw [h]
  clear h hdegree
  by_cases hij : i=j <;> by_cases hik : i=k <;> by_cases hil : i=l <;>
    by_cases hjk : j=k <;> by_cases hjl : j=l <;> by_cases hkl : k=l
  all_goals subst_vars
  all_goals norm_num [*,eq_comm,Finset.prod_insert,Finset.prod_singleton,
    MomentPolynomial.Monomial.independentMoment,fourTerm,pairTerm,
    MomentPolynomial.Monomial.mul,MomentPolynomial.Monomial.fullExponent,
    MomentPolynomial.Monomial.linear,RademacherFamily.signs,
    RademacherFamily.sign_moment,Rademacher.coin_expect,Rademacher.sign] at *

end Stochastic.Hutchinson
