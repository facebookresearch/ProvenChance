-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Law
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- An executable finite coupling has exact rational marginals. -/
structure Joint {A B : Nat} (left : Speculative.Mass A) (right : Speculative.Mass B) where
  weight : Fin A → Fin B → ℚ
  nonnegative : ∀ a b, 0 ≤ weight a b
  first : ∀ a, ∑ b, weight a b = left.values[a.val]
  second : ∀ b, ∑ a, weight a b = right.values[b.val]

theorem Joint.left_zero {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) (a : Fin A) (h : left.values[a.val] = 0) (b : Fin B) :
    joint.weight a b = 0 := by
  apply le_antisymm _ (joint.nonnegative a b)
  calc
    joint.weight a b ≤ ∑ slot, joint.weight a slot :=
      Finset.single_le_sum (fun slot _ => joint.nonnegative a slot) (Finset.mem_univ b)
    _ = 0 := (joint.first a).trans h

theorem Joint.right_zero {A B : Nat} {left : Speculative.Mass A} {right : Speculative.Mass B}
    (joint : Joint left right) (b : Fin B) (h : right.values[b.val] = 0) (a : Fin A) :
    joint.weight a b = 0 := by
  apply le_antisymm _ (joint.nonnegative a b)
  calc
    joint.weight a b ≤ ∑ slot, joint.weight slot b :=
      Finset.single_le_sum (fun slot _ => joint.nonnegative slot b) (Finset.mem_univ a)
    _ = 0 := (joint.second b).trans h

/-- Gluing uses a joint triple mass, with zero middle mass handled by the
proved zero marginals. No arbitrary conditional sample is substituted. -/
def triple {A B C : Nat} {p : Speculative.Mass A} {q : Speculative.Mass B} {r : Speculative.Mass C}
    (first : Joint p q) (second : Joint q r) (a : Fin A) (b : Fin B) (c : Fin C) : ℚ :=
  first.weight a b * second.weight b c / q.values[b.val]

theorem triple_nonnegative {A B C : Nat} {p : Speculative.Mass A} {q : Speculative.Mass B} {r : Speculative.Mass C}
    (first : Joint p q) (second : Joint q r) (a : Fin A) (b : Fin B) (c : Fin C) :
    0 ≤ triple first second a b c :=
  div_nonneg (mul_nonneg (first.nonnegative a b) (second.nonnegative b c)) (q.nonnegative b)

theorem triple_first {A B C : Nat} {p : Speculative.Mass A} {q : Speculative.Mass B} {r : Speculative.Mass C}
    (first : Joint p q) (second : Joint q r) (a : Fin A) (b : Fin B) :
    ∑ c, triple first second a b c = first.weight a b := by
  unfold triple
  rw [← Finset.sum_div,← Finset.mul_sum,second.first]
  by_cases h : q.values[b.val] = 0
  · rw [h,first.right_zero b h a]
    simp
  · exact mul_div_cancel_right₀ _ h

theorem triple_second {A B C : Nat} {p : Speculative.Mass A} {q : Speculative.Mass B} {r : Speculative.Mass C}
    (first : Joint p q) (second : Joint q r) (b : Fin B) (c : Fin C) :
    ∑ a, triple first second a b c = second.weight b c := by
  unfold triple
  rw [← Finset.sum_div,← Finset.sum_mul,first.second]
  by_cases h : q.values[b.val] = 0
  · rw [h,second.left_zero b h c]
    simp
  · exact mul_div_cancel_left₀ _ h

def glue {A B C : Nat} {p : Speculative.Mass A} {q : Speculative.Mass B} {r : Speculative.Mass C}
    (first : Joint p q) (second : Joint q r) : Joint p r where
  weight := fun a c => ∑ b, triple first second a b c
  nonnegative := fun a c => Finset.sum_nonneg (fun b _ => triple_nonnegative first second a b c)
  first := by
    intro a
    rw [Finset.sum_comm]
    simp_rw [triple_first]
    exact first.first a
  second := by
    intro c
    rw [Finset.sum_comm]
    simp_rw [triple_second]
    exact second.second c

end Stochastic.FiniteCoupling
