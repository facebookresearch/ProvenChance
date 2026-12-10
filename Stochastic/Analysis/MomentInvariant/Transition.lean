-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.MomentInvariant.PolynomialOps
public import Stochastic.Expectation.Rational
public import Init.Data.Vector.OfFn
@[expose] public section

namespace Stochastic.MomentInvariantPolynomial
open scoped BigOperators

def sum {dimension : Nat} : List (Polynomial dimension) → Polynomial dimension
  | [] => []
  | head::tail => head++sum tail

theorem value_sum {dimension : Nat} (polynomials : List (Polynomial dimension))
    (state : Fin dimension → ℚ) : value (sum polynomials) state =
      (polynomials.map (fun polynomial => value polynomial state)).sum := by
  induction polynomials with
  | nil => rfl
  | cons head tail ih => simp only [sum,value_append,ih,List.map_cons,List.sum_cons]

/-- Simultaneous polynomial updates with an actual finite uniform choice.
The state space is unbounded; no test-state enumeration validates a certificate. -/
structure Transition (dimension : Nat) where
  choices : Nat
  positive : 0 < choices
  update : Fin choices → Fin dimension → Polynomial dimension

def Transition.updated {dimension : Nat} (transition : Transition dimension)
    (choice : Fin transition.choices) (state : Fin dimension → ℚ) : Fin dimension → ℚ :=
  fun i => value (transition.update choice i) state

def Transition.program {dimension : Nat} (transition : Transition dimension)
    (state : Fin dimension → ℚ) : Program (Fin dimension → ℚ) :=
  .draw transition.choices transition.positive (fun choice =>
    let stored := _root_.Vector.ofFn (fun i => value (transition.update choice i) state)
    .pure (fun i => stored[i.val]))

def Transition.pullback {dimension : Nat} (transition : Transition dimension)
    (polynomial : Polynomial dimension) : Polynomial dimension :=
  scale (transition.choices : ℚ)⁻¹
    (sum (List.ofFn (fun choice => substitute polynomial (transition.update choice))))

theorem Transition.program_expect {dimension : Nat} (transition : Transition dimension)
    (polynomial : Polynomial dimension) (state : Fin dimension → ℚ) :
    (transition.program state).rationalExpect (value polynomial) =
      value (transition.pullback polynomial) state := by
  simp only [program,Program.rationalExpect_draw,
    Program.rationalExpect_pure,_root_.Vector.getElem_ofFn,pullback,value_scale,value_sum,List.map_ofFn,Function.comp_apply,value_substitute,
    List.sum_ofFn]

/-- An untrusted finite moment basis and rational recurrence matrix.
Acceptance checks the polynomial identity for every row symbolically. -/
structure Recurrence (dimension width : Nat) where
  basis : Fin width → Polynomial dimension
  matrix : Fin width → Fin width → ℚ

def Recurrence.row {dimension width : Nat} (certificate : Recurrence dimension width)
    (index : Fin width) : Polynomial dimension :=
  sum (List.ofFn (fun i => scale (certificate.matrix index i) (certificate.basis i)))

def Recurrence.check {dimension width : Nat} (certificate : Recurrence dimension width)
    (transition : Transition dimension) : Bool :=
  (List.finRange width).all (fun index =>
    checkEqual (transition.pullback (certificate.basis index)) (certificate.row index))

theorem Recurrence.check_sound {dimension width : Nat} (certificate : Recurrence dimension width)
    (transition : Transition dimension) (h : certificate.check transition = true)
    (state : Fin dimension → ℚ) (index : Fin width) :
    (transition.program state).rationalExpect (value (certificate.basis index)) =
      ∑ i, certificate.matrix index i*value (certificate.basis i) state := by
  have hrow := List.all_eq_true.mp h index (List.mem_finRange index)
  have hs := checkEqual_sound _ _ hrow state
  rw [← transition.program_expect] at hs
  simpa only [row,value_sum,List.map_ofFn,Function.comp_apply,value_scale,List.sum_ofFn] using hs

def Recurrence.apply {dimension width : Nat} (certificate : Recurrence dimension width)
    (moments : Fin width → ℚ) : Fin width → ℚ :=
  fun index => ∑ i, certificate.matrix index i*moments i

@[simp] theorem Recurrence.apply_eq {dimension width : Nat} (certificate : Recurrence dimension width)
    (moments : Fin width → ℚ) (index : Fin width) :
    certificate.apply moments index = ∑ i, certificate.matrix index i*moments i := by
  rfl

/-- A concrete return type materializes every preceding moment vector before
the next update; function-valued recurrence states are not execution caches. -/
def Recurrence.applyVector {dimension width : Nat} (certificate : Recurrence dimension width)
    (moments : _root_.Vector ℚ width) : _root_.Vector ℚ width :=
  _root_.Vector.ofFn (fun index => ∑ i, certificate.matrix index i*moments[i.val])

def Recurrence.predictVector {dimension width : Nat} (certificate : Recurrence dimension width)
    (count : Nat) (initial : _root_.Vector ℚ width) : _root_.Vector ℚ width :=
  match count with
  | 0 => initial
  | count+1 => certificate.applyVector (certificate.predictVector count initial)

def Recurrence.predict {dimension width : Nat} (certificate : Recurrence dimension width)
    (count : Nat) (initial : Fin width → ℚ) (index : Fin width) : ℚ :=
  (certificate.predictVector count (_root_.Vector.ofFn initial))[index.val]

@[simp] theorem Recurrence.predict_zero {dimension width : Nat} (certificate : Recurrence dimension width)
    (initial : Fin width → ℚ) (index : Fin width) : certificate.predict 0 initial index = initial index := by
  simp [predict,predictVector]

theorem Recurrence.predict_succ {dimension width : Nat} (certificate : Recurrence dimension width)
    (count : Nat) (initial : Fin width → ℚ) (index : Fin width) :
    certificate.predict (count+1) initial index =
      ∑ i, certificate.matrix index i*certificate.predict count initial i := by
  simp [predict,predictVector,applyVector]

/-- The finite program executes preceding iterations before its last update. -/
def Transition.iterate {dimension : Nat} (transition : Transition dimension)
    (count : Nat) (initial : Fin dimension → ℚ) : Program (Fin dimension → ℚ) :=
  match count with
  | 0 => .pure initial
  | count+1 => (transition.iterate count initial).bind transition.program

theorem Recurrence.iterate_expect {dimension width : Nat} (certificate : Recurrence dimension width)
    (transition : Transition dimension) (h : certificate.check transition = true)
    (count : Nat) (initial : Fin dimension → ℚ) (index : Fin width) :
    (transition.iterate count initial).rationalExpect (value (certificate.basis index)) =
      certificate.predict count (fun i => value (certificate.basis i) initial) index := by
  induction count generalizing index with
  | zero => simp only [Transition.iterate,Program.rationalExpect_pure,predict_zero]
  | succ count ih =>
      rw [Transition.iterate,Program.rationalExpect_bind]
      simp_rw [certificate.check_sound transition h]
      rw [Program.rationalExpect_sum]
      simp_rw [Program.rationalExpect_mul]
      simp only [predict_succ]
      exact Finset.sum_congr rfl (fun i _ => congrArg (certificate.matrix index i*·) (ih i))

theorem Recurrence.iterate_integral {dimension width : Nat} (certificate : Recurrence dimension width)
    (transition : Transition dimension) (h : certificate.check transition = true)
    (count : Nat) (initial : Fin dimension → ℚ) (index : Fin width) :
    (certificate.predict count (fun i => value (certificate.basis i) initial) index : ℝ) =
      ∫ state, (value (certificate.basis index) state : ℝ)
        ∂(transition.iterate count initial).law.toMeasure := by
  rw [← Program.rationalExpect_integral,certificate.iterate_expect transition h]

end Stochastic.MomentInvariantPolynomial
