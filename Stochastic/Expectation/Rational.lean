-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Expectation
@[expose] public section

namespace Stochastic.Program
open scoped BigOperators
variable {α β : Type*}

/-- Exact rational expectation follows the actual finite program tree. -/
def rationalExpect (program : Program α) (observable : α → ℚ) : ℚ :=
  match program with
  | .pure value => observable value
  | .draw count _ next => (count : ℚ)⁻¹ * ∑ i, rationalExpect (next i) observable

@[simp] theorem rationalExpect_pure (value : α) (observable : α → ℚ) :
    (Program.pure value).rationalExpect observable = observable value := rfl

@[simp] theorem rationalExpect_draw (count : Nat) (positive : 0 < count)
    (next : Fin count → Program α) (observable : α → ℚ) :
    (Program.draw count positive next).rationalExpect observable =
      (count : ℚ)⁻¹ * ∑ i, (next i).rationalExpect observable := rfl

theorem rationalExpect_cast (program : Program α) (observable : α → ℚ) :
    (program.rationalExpect observable : ℝ) = program.expect (fun value => (observable value : ℝ)) := by
  induction program with
  | pure value => rfl
  | draw count positive next ih =>
      simp only [rationalExpect,expect_draw,smul_eq_mul]
      push_cast
      congr 1
      exact Finset.sum_congr rfl (fun i _ => ih i)

@[simp] theorem rationalExpect_bind (program : Program α) (next : α → Program β)
    (observable : β → ℚ) :
    (program.bind next).rationalExpect observable =
      program.rationalExpect (fun value => (next value).rationalExpect observable) := by
  induction program with
  | pure value => rfl
  | draw count positive choices ih =>
      simp only [draw_bind,rationalExpect_draw,ih]

@[simp] theorem rationalExpect_map (program : Program α) (f : α → β)
    (observable : β → ℚ) :
    (program.map f).rationalExpect observable = program.rationalExpect (fun value => observable (f value)) := by
  simp only [map,rationalExpect_bind,rationalExpect_pure]

theorem rationalExpect_add (program : Program α) (first second : α → ℚ) :
    program.rationalExpect (fun value => first value+second value) =
      program.rationalExpect first+program.rationalExpect second := by
  induction program with
  | pure value => rfl
  | draw count positive next ih =>
      simp only [rationalExpect_draw,ih,Finset.sum_add_distrib,mul_add]

theorem rationalExpect_mul (program : Program α) (coefficient : ℚ) (observable : α → ℚ) :
    program.rationalExpect (fun value => coefficient*observable value) =
      coefficient*program.rationalExpect observable := by
  induction program with
  | pure value => rfl
  | draw count positive next ih =>
      simp only [rationalExpect_draw,ih,← Finset.mul_sum]
      ring

theorem rationalExpect_const (program : Program α) (coefficient : ℚ) :
    program.rationalExpect (fun _ => coefficient) = coefficient := by
  have h := program.expect_const (coefficient : ℝ)
  rw [← rationalExpect_cast] at h
  exact_mod_cast h

theorem rationalExpect_sum {ι : Type*} (program : Program α) (indices : Finset ι)
    (observables : ι → α → ℚ) :
    program.rationalExpect (fun value => ∑ i ∈ indices, observables i value) =
      ∑ i ∈ indices, program.rationalExpect (observables i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,rationalExpect_const]
  | @insert i indices hi ih =>
      simp only [Finset.sum_insert hi,rationalExpect_add,ih]

theorem rationalExpect_integral [MeasurableSpace α] [MeasurableSingletonClass α]
    (program : Program α) (observable : α → ℚ) :
    (program.rationalExpect observable : ℝ) =
      ∫ value, (observable value : ℝ) ∂program.law.toMeasure := by
  rw [rationalExpect_cast,expect_eq_integral]

end Stochastic.Program
