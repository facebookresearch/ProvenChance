-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.MomentPolynomial

@[expose] public section

/-! Checked construction of moment polynomials. Multiplication collects
repeated sites in their marginal exponent. The degree accounting proves
which limited-independence budget an expanded moment actually requires. -/

namespace Stochastic.MomentPolynomial

open scoped BigOperators

variable {ι Ω : Type*} [DecidableEq ι]

def Monomial.fullExponent (term : Monomial ι) (i : ι) : Nat :=
  if i ∈ term.sites then term.exponent i else 0

noncomputable def Monomial.mul (left right : Monomial ι) : Monomial ι where
  sites := left.sites ∪ right.sites
  exponent i := left.fullExponent i+right.fullExponent i
  positive i hi := by
    rcases Finset.mem_union.mp hi with hl | hr
    · have h := left.positive i hl
      simp only [Monomial.fullExponent, hl, ↓reduceIte]
      omega
    · have h := right.positive i hr
      simp only [Monomial.fullExponent, hr, ↓reduceIte]
      omega
  coefficient := left.coefficient*right.coefficient

theorem Monomial.sum_fullExponent (term : Monomial ι) (S : Finset ι) (hS : term.sites ⊆ S) :
    (∑ i ∈ S, term.fullExponent i) = term.degree := by
  have h := Finset.sum_subset (f := term.fullExponent) hS
    (fun i _ hi => by simp only [Monomial.fullExponent, hi, ↓reduceIte])
  rw [← h]
  simp only [Monomial.fullExponent, Monomial.degree]
  exact Finset.sum_congr rfl (fun i hi => by rw [ite_eq_left hi])

theorem Monomial.mul_degree (left right : Monomial ι) :
    (left.mul right).degree = left.degree+right.degree := by
  simp only [Monomial.degree, Monomial.mul, Finset.sum_add_distrib]
  rw [left.sum_fullExponent _ Finset.subset_union_left,
    right.sum_fullExponent _ Finset.subset_union_right]
  rfl

theorem Monomial.prod_fullExponent (term : Monomial ι) (S : Finset ι) (hS : term.sites ⊆ S)
    (X : ι → Ω → ℝ) (omega : Ω) :
    (∏ i ∈ S, X i omega ^ term.fullExponent i) = ∏ i ∈ term.sites, X i omega ^ term.exponent i := by
  have h := Finset.prod_subset (f := fun i => X i omega ^ term.fullExponent i) hS
    (fun i _ hi => by simp [Monomial.fullExponent, hi])
  rw [← h]
  exact Finset.prod_congr rfl (fun i hi => by rw [Monomial.fullExponent, ite_eq_left hi])

theorem Monomial.mul_value (left right : Monomial ι) (X : ι → Ω → ℝ) :
    (left.mul right).value X = left.value X*right.value X := by
  funext omega
  simp only [Monomial.value, Monomial.mul, pow_add, Finset.prod_mul_distrib, Pi.mul_apply]
  rw [left.prod_fullExponent _ Finset.subset_union_left,
    right.prod_fullExponent _ Finset.subset_union_right]
  ring

noncomputable def Monomial.constant (c : ℝ) : Monomial ι := ⟨∅,fun _ => 0,by simp,c⟩

theorem Monomial.constant_degree (c : ℝ) : (Monomial.constant (ι := ι) c).degree = 0 := by
  simp only [Monomial.degree, Monomial.constant, Finset.sum_empty]

theorem Monomial.constant_value (c : ℝ) (X : ι → Ω → ℝ) :
    (Monomial.constant c).value X = fun _ => c := by
  funext omega
  simp only [Monomial.value, Monomial.constant, Finset.prod_empty, mul_one]

noncomputable def multiply (left right : List (Monomial ι)) : List (Monomial ι) :=
  left.flatMap fun a => right.map a.mul

theorem value_append (left right : List (Monomial ι)) (X : ι → Ω → ℝ) :
    value (left++right) X = value left X+value right X := by
  funext omega
  simp only [value, List.map_append, List.sum_append, Pi.add_apply]

theorem value_map_mul (term : Monomial ι) (terms : List (Monomial ι)) (X : ι → Ω → ℝ) :
    value (terms.map term.mul) X = term.value X*value terms X := by
  induction terms with
  | nil =>
      funext omega
      simp only [List.map_nil, value_nil, Pi.mul_apply, mul_zero]
  | cons head terms ih =>
      rw [List.map_cons, value_cons, Monomial.mul_value, ih, value_cons]
      funext omega
      change term.value X omega*head.value X omega+term.value X omega*value terms X omega =
        term.value X omega*(head.value X omega+value terms X omega)
      ring

theorem value_multiply (left right : List (Monomial ι)) (X : ι → Ω → ℝ) :
    value (multiply left right) X = value left X*value right X := by
  induction left with
  | nil =>
      funext omega
      simp only [multiply, List.flatMap_nil, value_nil, Pi.mul_apply, zero_mul]
  | cons head left ih =>
      change value (right.map head.mul ++ multiply left right) X = value (head::left) X*value right X
      rw [value_append, value_map_mul, ih, value_cons]
      funext omega
      change head.value X omega*value right X omega+value left X omega*value right X omega =
        (head.value X omega+value left X omega)*value right X omega
      ring

theorem multiply_degree (left right : List (Monomial ι)) (a b : Nat)
    (hl : ∀ term ∈ left, term.degree ≤ a) (hr : ∀ term ∈ right, term.degree ≤ b) :
    ∀ term ∈ multiply left right, term.degree ≤ a+b := by
  intro term ht
  obtain ⟨l,hlm,htmap⟩ := List.mem_flatMap.mp ht
  obtain ⟨r,hrm,rfl⟩ := List.mem_map.mp htmap
  rw [Monomial.mul_degree]
  exact Nat.add_le_add (hl l hlm) (hr r hrm)

noncomputable def power (terms : List (Monomial ι)) : Nat → List (Monomial ι)
  | 0 => [Monomial.constant 1]
  | n+1 => multiply (power terms n) terms

theorem value_power (terms : List (Monomial ι)) (n : Nat) (X : ι → Ω → ℝ) :
    value (power terms n) X = value terms X ^ n := by
  induction n with
  | zero =>
      rw [power, value_cons, value_nil, Monomial.constant_value]
      funext omega
      change (1 : ℝ)+0 = 1
      norm_num
  | succ n ih => rw [power, value_multiply, ih, pow_succ]

theorem power_degree (terms : List (Monomial ι)) (d n : Nat)
    (hd : ∀ term ∈ terms, term.degree ≤ d) :
    ∀ term ∈ power terms n, term.degree ≤ n*d := by
  induction n with
  | zero =>
      intro term ht
      have he : term = Monomial.constant 1 := by simpa only [power, List.mem_singleton] using ht
      rw [he, Monomial.constant_degree, Nat.zero_mul]
  | succ n ih =>
      simpa only [power, Nat.succ_mul] using multiply_degree (power terms n) terms (n*d) d ih hd

end Stochastic.MomentPolynomial
