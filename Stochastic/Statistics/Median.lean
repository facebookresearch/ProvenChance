-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Concentration
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Count

@[expose] public section

namespace Stochastic.Statistics

open scoped BigOperators

/-- An odd-sized median, implemented by merge sort. Ties are retained with
their multiplicities; no distinctness assumption is needed. -/
def median {α : Type*} [LinearOrder α] (b : Nat) (values : Fin (2*b+1) → α) : α :=
  ((List.ofFn values).mergeSort (· ≤ ·))[b]'(by simp; omega)

theorem countP_ofFn {α : Type*} {n : Nat} (values : Fin n → α) (p : α → Bool) :
    (List.ofFn values).countP p = ∑ i : Fin n, if p (values i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]
      omega

theorem sorted_count_ge {α : Type*} [LinearOrder α] (l : List α) (hs : l.SortedLE)
    (b : Nat) (hb : b < l.length) (t : α) (ht : t ≤ l[b]) :
    l.length-b ≤ l.countP (fun x => decide (t ≤ x)) := by
  have htail : (l.drop b).countP (fun x => decide (t ≤ x)) = (l.drop b).length := by
    apply List.countP_eq_length.mpr
    intro x hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_drop] at hi
    have hbi : b+i < l.length := by omega
    have hg := hs.getElem_le_getElem_of_le (i := b) (j := b+i) (hi := hb) (hj := hbi) (by omega)
    have hx' : l[b+i] = x := by simpa only [List.getElem_drop] using he
    exact decide_eq_true (ht.trans (hx' ▸ hg))
  have h := congrArg (fun xs => xs.countP (fun x => decide (t ≤ x))) (List.take_append_drop b l)
  rw [List.countP_append, htail, List.length_drop] at h
  omega

theorem sorted_count_le {α : Type*} [LinearOrder α] (l : List α) (hs : l.SortedLE)
    (b : Nat) (hb : b < l.length) (t : α) (ht : l[b] ≤ t) :
    b+1 ≤ l.countP (fun x => decide (x ≤ t)) := by
  have hhead : (l.take (b+1)).countP (fun x => decide (x ≤ t)) = (l.take (b+1)).length := by
    apply List.countP_eq_length.mpr
    intro x hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take] at hi
    have hil : i < l.length := by omega
    have hib : i ≤ b := by omega
    have hg := hs.getElem_le_getElem_of_le (i := i) (j := b) (hi := hil) (hj := hb) hib
    have hx' : l[i] = x := by simpa only [List.getElem_take] using he
    exact decide_eq_true ((hx' ▸ hg).trans ht)
  have h := congrArg (fun xs => xs.countP (fun x => decide (x ≤ t)))
    (List.take_append_drop (b+1) l)
  rw [List.countP_append, hhead, List.length_take, Nat.min_eq_left (by omega)] at h
  omega

/-- A median can leave an absolute-error interval only when a strict majority
of block estimates leave that interval. Endpoints use the same weak inequality
as the statistical bad event. -/
theorem median_bad_count (b : Nat) (values : Fin (2*b+1) → ℝ) (mean ε : ℝ)
    (hbad : ε ≤ |median b values-mean|) :
    b+1 ≤ (List.ofFn values).countP (fun x => decide (ε ≤ |x-mean|)) := by
  let l := (List.ofFn values).mergeSort (· ≤ ·)
  have hl : l.length = 2*b+1 := by simp [l]
  have hs : l.SortedLE := List.sortedLE_mergeSort
  have hm : median b values = l[b]'(by omega) := rfl
  rw [hm] at hbad
  have hp := (List.mergeSort_perm (List.ofFn values) (· ≤ ·)).countP_eq
    (fun x => decide (ε ≤ |x-mean|))
  change l.countP _ = _ at hp
  rw [← hp]
  rcases le_abs.mp hbad with hpos | hneg
  · have ht : mean+ε ≤ l[b] := by linarith
    have hc := sorted_count_ge l hs b (by omega) (mean+ε) ht
    have hmono : l.countP (fun x => decide (mean+ε ≤ x)) ≤
        l.countP (fun x => decide (ε ≤ |x-mean|)) := by
      apply List.countP_mono_left
      intro x _ hx
      apply decide_eq_true
      have hx' := of_decide_eq_true hx
      exact le_abs_self (x-mean) |>.trans' (by linarith)
    omega
  · have ht : l[b] ≤ mean-ε := by linarith
    have hc := sorted_count_le l hs b (by omega) (mean-ε) ht
    have hmono : l.countP (fun x => decide (x ≤ mean-ε)) ≤
        l.countP (fun x => decide (ε ≤ |x-mean|)) := by
      apply List.countP_mono_left
      intro x _ hx
      apply decide_eq_true
      have hx' := of_decide_eq_true hx
      exact neg_le_abs (x-mean) |>.trans' (by linarith)
    omega

theorem median_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : ∀ a b, a ≤ b ↔ f a ≤ f b)
    (b : Nat) (values : Fin (2*b+1) → α) :
    f (median b values) = median b (fun i => f (values i)) := by
  have hm := List.map_mergeSort (l := List.ofFn values) (f := f)
    (r := fun a b => decide (a ≤ b)) (s := fun a b => decide (a ≤ b))
    (fun a _ b _ => by simp only [hf])
  have h := congrArg (fun l : List β => l[b]?) hm
  simpa only [List.map_ofFn, List.getElem?_map, List.getElem?_eq_getElem,
    List.length_mergeSort, List.length_ofFn, show b < 2*b+1 by omega,
    Option.map_some, Option.some.injEq, median, Function.comp_def] using h

end Stochastic.Statistics
