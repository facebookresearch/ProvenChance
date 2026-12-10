-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.HutchinsonExecution
@[expose] public section
namespace Stochastic.Hutchinson
open scoped BigOperators

def Operator.identity (n : Nat) : Operator n where
  apply v := v
  matrix := 1
  apply_eq v i := by simp [Matrix.one_apply,ite_mul]

def Operator.comp {n : Nat} (first second : Operator n) : Operator n where
  apply v := first.apply (second.apply v)
  matrix := first.matrix*second.matrix
  apply_eq v i := by
    rw [first.apply_eq]
    simp_rw [second.apply_eq,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

def Operator.power {n : Nat} (operator : Operator n) : Nat → Operator n
  | 0 => Operator.identity n
  | steps+1 => Operator.comp (operator.power steps) operator

theorem Operator.power_matrix {n : Nat} (operator : Operator n) (steps : Nat) :
    (operator.power steps).matrix = operator.matrix^steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    change (operator.power steps).matrix*operator.matrix = operator.matrix^(steps+1)
    rw [ih,pow_succ]

def applySteps {n : Nat} (operator : Operator n) : Nat → Vector ℚ n → Vector ℚ n
  | 0,v => v
  | steps+1,v => applySteps operator steps (operator.apply v)

theorem applySteps_eq {n : Nat} (operator : Operator n) (steps : Nat) (v : Vector ℚ n) :
    applySteps operator steps v = (operator.power steps).apply v := by
  induction steps generalizing v with
  | zero => rfl
  | succ steps ih => exact ih (operator.apply v)

/-- Repeated sparse matrix-vector products implement matrix powers without
constructing the matrix power in the executable path. -/
def Operator.iterated {n : Nat} (operator : Operator n) (steps : Nat) : Operator n where
  apply v := applySteps operator steps v
  matrix := operator.matrix^steps
  apply_eq v i := by
    rw [applySteps_eq,(operator.power steps).apply_eq,operator.power_matrix]

end Stochastic.Hutchinson
