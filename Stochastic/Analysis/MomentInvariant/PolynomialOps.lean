-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.MomentInvariant.Polynomial
@[expose] public section

namespace Stochastic.MomentInvariantPolynomial
open scoped BigOperators

def constant {dimension : Nat} (coefficient : ℚ) : Polynomial dimension :=
  [(fun _ => 0,coefficient)]

theorem value_constant {dimension : Nat} (coefficient : ℚ) (state : Fin dimension → ℚ) :
    value (constant coefficient) state = coefficient := by
  simp [constant,value,monomialValue]

def coordinate {dimension : Nat} (index : Fin dimension) : Polynomial dimension :=
  [(fun i => if i = index then 1 else 0,1)]

theorem value_variable {dimension : Nat} (index : Fin dimension) (state : Fin dimension → ℚ) :
    value (coordinate index) state = state index := by
  simp [coordinate,value,monomialValue]

def scale {dimension : Nat} (coefficient : ℚ) (polynomial : Polynomial dimension) :
    Polynomial dimension := polynomial.map (fun term => (term.1,coefficient*term.2))

theorem value_scale {dimension : Nat} (coefficient : ℚ) (polynomial : Polynomial dimension)
    (state : Fin dimension → ℚ) : value (scale coefficient polynomial) state = coefficient*value polynomial state := by
  induction polynomial with
  | nil => simp [scale,value]
  | cons head tail ih =>
      change (coefficient*head.2)*monomialValue head.1 state+value (scale coefficient tail) state =
        coefficient*(head.2*monomialValue head.1 state+value tail state)
      rw [ih]
      ring

theorem monomialValue_add {dimension : Nat} (first second : Exponent dimension)
    (state : Fin dimension → ℚ) :
    monomialValue (fun i => first i+second i) state =
      monomialValue first state*monomialValue second state := by
  simp only [monomialValue,pow_add,Finset.prod_mul_distrib]

def termMultiply {dimension : Nat} (term : Term dimension) (polynomial : Polynomial dimension) :
    Polynomial dimension :=
  polynomial.map (fun other => (fun i => term.1 i+other.1 i,term.2*other.2))

theorem value_termMultiply {dimension : Nat} (term : Term dimension) (polynomial : Polynomial dimension)
    (state : Fin dimension → ℚ) : value (termMultiply term polynomial) state =
      term.2*monomialValue term.1 state*value polynomial state := by
  induction polynomial with
  | nil => simp [termMultiply,value]
  | cons head tail ih =>
      change (term.2*head.2)*monomialValue (fun i => term.1 i+head.1 i) state+
        value (termMultiply term tail) state =
          term.2*monomialValue term.1 state*(head.2*monomialValue head.1 state+value tail state)
      rw [monomialValue_add,ih]
      ring

def multiply {dimension : Nat} : Polynomial dimension → Polynomial dimension → Polynomial dimension
  | [], _ => []
  | head::tail, other => termMultiply head other++multiply tail other

theorem value_multiply {dimension : Nat} (first second : Polynomial dimension)
    (state : Fin dimension → ℚ) : value (multiply first second) state = value first state*value second state := by
  induction first with
  | nil => simp [multiply,value]
  | cons head tail ih =>
      rw [multiply,value_append,value_termMultiply,ih]
      change _ = (head.2*monomialValue head.1 state+value tail state)*value second state
      ring

def power {dimension : Nat} (polynomial : Polynomial dimension) : Nat → Polynomial dimension
  | 0 => constant 1
  | count+1 => multiply polynomial (power polynomial count)

theorem value_power {dimension : Nat} (polynomial : Polynomial dimension) (count : Nat)
    (state : Fin dimension → ℚ) : value (power polynomial count) state = value polynomial state^count := by
  induction count with
  | zero => simp only [power,value_constant,pow_zero]
  | succ count ih => rw [power,value_multiply,ih,pow_succ]; ring

def product {dimension : Nat} : List (Polynomial dimension) → Polynomial dimension
  | [] => constant 1
  | head::tail => multiply head (product tail)

theorem value_product {dimension : Nat} (polynomials : List (Polynomial dimension))
    (state : Fin dimension → ℚ) : value (product polynomials) state =
      (polynomials.map (fun polynomial => value polynomial state)).prod := by
  induction polynomials with
  | nil => simp only [product,value_constant,List.map_nil,List.prod_nil]
  | cons head tail ih => simp only [product,value_multiply,ih,List.map_cons,List.prod_cons]

def substituteTerm {dimension : Nat} (term : Term dimension) (substitutions : Fin dimension → Polynomial dimension) :
    Polynomial dimension :=
  scale term.2 (product (List.ofFn (fun i => power (substitutions i) (term.1 i))))

theorem value_substituteTerm {dimension : Nat} (term : Term dimension)
    (substitutions : Fin dimension → Polynomial dimension) (state : Fin dimension → ℚ) :
    value (substituteTerm term substitutions) state =
      term.2*monomialValue term.1 (fun i => value (substitutions i) state) := by
  simp only [substituteTerm,value_scale,value_product,List.map_ofFn,Function.comp_apply,
    value_power,List.prod_ofFn,monomialValue]

def substitute {dimension : Nat} : Polynomial dimension → (Fin dimension → Polynomial dimension) → Polynomial dimension
  | [], _ => []
  | head::tail, substitutions => substituteTerm head substitutions++substitute tail substitutions

theorem value_substitute {dimension : Nat} (polynomial : Polynomial dimension)
    (substitutions : Fin dimension → Polynomial dimension) (state : Fin dimension → ℚ) :
    value (substitute polynomial substitutions) state = value polynomial (fun i => value (substitutions i) state) := by
  induction polynomial with
  | nil => rfl
  | cons head tail ih =>
      rw [substitute,value_append,value_substituteTerm,ih]
      rfl

end Stochastic.MomentInvariantPolynomial
