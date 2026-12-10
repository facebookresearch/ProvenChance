-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.StationaryKernel
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators ENNReal

/-- Executable finite transition multiplication preserves the exact normalized
rational distribution and agrees with the PMF bind semantics. -/
def push {A B : Nat} (initial : Speculative.Mass A) (rows : Fin A → Speculative.Mass B) : Speculative.Mass B where
  values := Vector.ofFn (fun b => ∑ a, initial.values[a.val]*(rows a).values[b.val])
  nonnegative := by
    intro b
    rw [Vector.getElem_ofFn]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (initial.nonnegative a) ((rows a).nonnegative b))
  normalized := by
    simp only [Vector.getElem_ofFn]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h : ∀ a : Fin A, (∑ b : Fin B, (rows a).values[b.val])=1 := fun a => (rows a).normalized
    simp_rw [h,mul_one]
    exact initial.normalized

@[simp] theorem push_value {A B : Nat} (initial : Speculative.Mass A) (rows : Fin A → Speculative.Mass B) (b : Fin B) :
    (push initial rows).values[b.val]=∑ a, initial.values[a.val]*(rows a).values[b.val] := by
  simp only [push,Vector.getElem_ofFn]

theorem push_pmf {A B : Nat} (initial : Speculative.Mass A) (rows : Fin A → Speculative.Mass B) :
    (push initial rows).pmf=initial.pmf.bind (fun a => (rows a).pmf) := by
  apply PMF.ext
  intro b
  rw [Speculative.Mass.pmf_apply,push_value,CFTP.rational_sum_ofReal _
    (fun a => mul_nonneg (initial.nonnegative a) ((rows a).nonnegative b)),PMF.bind_apply,tsum_fintype]
  simp only [Speculative.Mass.pmf_apply,Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact ENNReal.ofReal_mul (by exact_mod_cast initial.nonnegative a)

/-- Powers of the same executable finite kernel retain exact rational masses. -/
def iterate {N : Nat} (rows : Fin N → Speculative.Mass N) : Nat → Speculative.Mass N → Speculative.Mass N
  | 0,initial => initial
  | n+1,initial => push (iterate rows n initial) rows

theorem iterate_succ_pmf {N : Nat} (rows : Fin N → Speculative.Mass N) (n : Nat) (initial : Speculative.Mass N) :
    (iterate rows (n+1) initial).pmf=(iterate rows n initial).pmf.bind (fun a => (rows a).pmf) :=
  push_pmf _ _

end Stochastic.FiniteCoupling
