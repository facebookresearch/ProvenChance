-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Expectation
@[expose] public section

namespace Stochastic.MomentInvariantPolynomial
open scoped BigOperators

abbrev Exponent (dimension : Nat) := Fin dimension → Nat
abbrev Term (dimension : Nat) := Exponent dimension × ℚ
abbrev Polynomial (dimension : Nat) := List (Term dimension)

def monomialValue {dimension : Nat} (exponent : Exponent dimension)
    (state : Fin dimension → ℚ) : ℚ := ∏ i, state i ^ exponent i

def value {dimension : Nat} (polynomial : Polynomial dimension)
    (state : Fin dimension → ℚ) : ℚ :=
  (polynomial.map (fun term => term.2 * monomialValue term.1 state)).sum

def exponentEqual {dimension : Nat} (first second : Exponent dimension) : Bool :=
  (List.finRange dimension).all (fun i => decide (first i = second i))

theorem exponentEqual_sound {dimension : Nat} {first second : Exponent dimension}
    (h : exponentEqual first second = true) : first = second := by
  funext i
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

def insertTerm {dimension : Nat} (term : Term dimension) :
    Polynomial dimension → Polynomial dimension
  | [] => [term]
  | head :: tail =>
      if exponentEqual term.1 head.1 then (head.1,term.2+head.2) :: tail
      else head :: insertTerm term tail

theorem value_insertTerm {dimension : Nat} (term : Term dimension)
    (polynomial : Polynomial dimension) (state : Fin dimension → ℚ) :
    value (insertTerm term polynomial) state =
      term.2 * monomialValue term.1 state + value polynomial state := by
  induction polynomial with
  | nil => simp [insertTerm,value]
  | cons head tail ih =>
      by_cases h : exponentEqual term.1 head.1 = true
      · have he := exponentEqual_sound h
        simp only [insertTerm,h,↓reduceIte,value,List.map_cons,List.sum_cons]
        rw [he]
        ring
      · simp only [insertTerm,h,value,List.map_cons,List.sum_cons]
        change head.2*monomialValue head.1 state + value (insertTerm term tail) state =
          term.2*monomialValue term.1 state +
            (head.2*monomialValue head.1 state+value tail state)
        rw [ih]
        ring

def reduce {dimension : Nat} (polynomial : Polynomial dimension) : Polynomial dimension :=
  polynomial.foldr insertTerm []

theorem value_reduce {dimension : Nat} (polynomial : Polynomial dimension)
    (state : Fin dimension → ℚ) : value (reduce polynomial) state = value polynomial state := by
  induction polynomial with
  | nil => rfl
  | cons head tail ih =>
      simp only [reduce,List.foldr_cons]
      rw [value_insertTerm]
      change _ = head.2*monomialValue head.1 state+value tail state
      rw [← ih]
      rfl

def checkZero {dimension : Nat} (polynomial : Polynomial dimension) : Bool :=
  (reduce polynomial).all (fun term => decide (term.2 = 0))

theorem checkZero_sound {dimension : Nat} (polynomial : Polynomial dimension)
    (h : checkZero polynomial = true) (state : Fin dimension → ℚ) :
    value polynomial state = 0 := by
  rw [← value_reduce polynomial state]
  unfold value
  apply List.sum_eq_zero
  intro coefficient hc
  obtain ⟨term,ht,rfl⟩ := List.mem_map.mp hc
  have hz : term.2 = 0 := of_decide_eq_true (List.all_eq_true.mp h term ht)
  rw [hz,zero_mul]

def negate {dimension : Nat} (polynomial : Polynomial dimension) : Polynomial dimension :=
  polynomial.map (fun term => (term.1,-term.2))

theorem value_negate {dimension : Nat} (polynomial : Polynomial dimension)
    (state : Fin dimension → ℚ) : value (negate polynomial) state = -value polynomial state := by
  induction polynomial with
  | nil => rfl
  | cons head tail ih =>
      change (-head.2)*monomialValue head.1 state + value (negate tail) state =
        -(head.2*monomialValue head.1 state+value tail state)
      rw [ih]
      ring

theorem value_append {dimension : Nat} (first second : Polynomial dimension)
    (state : Fin dimension → ℚ) : value (first++second) state = value first state+value second state := by
  simp only [value,List.map_append,List.sum_append]

def checkEqual {dimension : Nat} (first second : Polynomial dimension) : Bool :=
  checkZero (first++negate second)

theorem checkEqual_sound {dimension : Nat} (first second : Polynomial dimension)
    (h : checkEqual first second = true) (state : Fin dimension → ℚ) :
    value first state = value second state := by
  have hz := checkZero_sound (first++negate second) h state
  rw [value_append,value_negate] at hz
  linarith

end Stochastic.MomentInvariantPolynomial
