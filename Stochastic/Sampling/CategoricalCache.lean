-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalEntropyWindow
public import Stochastic.Sampling.BitExecution

@[expose] public section
namespace Stochastic.CategoricalDigits
open scoped BigOperators

theorem Table.residue_next {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) :
    table.residue (depth+1) i = (2*table.residue depth i)%table.denominator := by
  unfold Table.residue
  rw [Nat.pow_succ,show 2^depth*2*table.weights i=2*(2^depth*table.weights i) by ring]
  simp only [Nat.mul_mod,Nat.mod_mod]

/-- One eagerly materialized residue vector. Runtime entries remain below
one common denominator; previous vectors are not retained by function closures. -/
structure Table.Cache {M : Nat} (table : Table M) (depth : Nat) where
  values : Vector Nat M
  agrees : ∀ i : Fin M, values[i.val] = table.residue depth i

def Table.Cache.initial {M : Nat} (table : Table M) : table.Cache 0 where
  values := Vector.ofFn table.weights
  agrees i := by
    simp only [Vector.getElem_ofFn,Table.residue,Nat.pow_zero,Nat.one_mul,
      Nat.mod_eq_of_lt (table.proper i)]

def Table.Cache.next {M depth : Nat} {table : Table M} (cache : table.Cache depth) : table.Cache (depth+1) where
  values := cache.values.map (fun value => (2*value)%table.denominator)
  agrees i := by rw [Vector.getElem_map,cache.agrees i,table.residue_next]

def Table.Cache.digit {M depth : Nat} {table : Table M} (cache : table.Cache depth) (i : Fin M) : Nat :=
  2*cache.values[i.val]/table.denominator

theorem Table.Cache.digit_correct {M depth : Nat} {table : Table M} (cache : table.Cache depth) (i : Fin M) :
    cache.digit i = table.digit depth i := by
  unfold Table.Cache.digit Table.digit
  rw [cache.agrees]

def Table.Cache.leaves {M depth : Nat} {table : Table M} (cache : table.Cache depth) : Nat := ∑ i, cache.digit i

theorem Table.Cache.leaves_correct {M depth : Nat} {table : Table M} (cache : table.Cache depth) :
    cache.leaves = table.leaves depth := by
  unfold Table.Cache.leaves Table.leaves
  simp_rw [cache.digit_correct]

def Table.Cache.leafSet {M depth : Nat} {table : Table M} (cache : table.Cache depth) : Finset (Fin M) :=
  Finset.univ.filter (fun i => cache.digit i = 1)

theorem Table.Cache.leafSet_correct {M depth : Nat} {table : Table M} (cache : table.Cache depth) :
    cache.leafSet = table.leafSet depth := by
  unfold Table.Cache.leafSet Table.leafSet
  simp_rw [cache.digit_correct]

/-- The leaf indices in their existing order. Filtering the ordered range avoids
sorting on the accepted path. -/
def Table.Cache.linearLeaves {M depth : Nat} {table : Table M} (cache : table.Cache depth) : List (Fin M) :=
  (List.finRange M).filter (fun i => cache.digit i = 1)

theorem Table.Cache.linearLeaves_correct {M depth : Nat} {table : Table M} (cache : table.Cache depth) :
    cache.linearLeaves = cache.leafSet.sort (fun i j => i ≤ j) := by
  symm
  apply cache.leafSet.sortedLT_sort.eq_of_mem_iff
    (((List.sortedLT_finRange M).pairwise.filter (fun i => cache.digit i = 1)).sortedLT)
  intro i
  simp only [Table.Cache.leafSet,List.mem_filter,List.mem_finRange,
    Finset.mem_sort,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]

theorem Table.Cache.linearLeaves_length {M depth : Nat} {table : Table M} (cache : table.Cache depth) :
    cache.linearLeaves.length = table.leaves depth := by
  rw [cache.linearLeaves_correct,Finset.length_sort,cache.leafSet_correct,table.leaf_card depth]

def Table.Cache.leaf {M depth : Nat} {table : Table M} (cache : table.Cache depth)
    (index : Fin (table.leaves depth)) : Fin M :=
  cache.linearLeaves[index.val]'(by rw [cache.linearLeaves_length]; exact index.isLt)

theorem Table.Cache.leaf_correct {M depth : Nat} {table : Table M} (cache : table.Cache depth)
    (index : Fin (table.leaves depth)) : cache.leaf index = (table.leafEquiv depth index).val := by
  unfold Table.Cache.leaf
  change cache.linearLeaves[index.val]'(by rw [cache.linearLeaves_length]; exact index.isLt) =
    ((table.leafSet depth).orderIsoOfFin (table.leaf_card depth) index).val
  simp only [cache.linearLeaves_correct,cache.leafSet_correct,
    Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply]
  rfl

def Table.Cache.childrenEquiv {M depth : Nat} {table : Table M} (cache : table.Cache depth) :
    (Fin (table.active depth) × Bool) ≃ Fin (table.leaves depth) ⊕ Fin (table.active (depth+1)) :=
  (Equiv.prodCongr (Equiv.refl _) bitFinEquiv).trans <|
    finProdFinEquiv.trans <|
      (finCongr (show table.active depth*2=cache.leaves+table.active (depth+1) by
        rw [cache.leaves_correct]; have := table.branch_conservation depth; omega)).trans <|
        finSumFinEquiv.symm.trans (Equiv.sumCongr (finCongr cache.leaves_correct) (Equiv.refl _))

theorem sum_split_cast {a b c : Nat} (h : a=b) (x : Fin (a+c)) :
    Sum.map (finCongr h) (Equiv.refl (Fin c)) (finSumFinEquiv.symm x) =
      finSumFinEquiv.symm (finCongr (congrArg (fun n => n+c) h) x) := by
  cases h
  simp

theorem Table.Cache.children_correct {M depth : Nat} {table : Table M} (cache : table.Cache depth)
    (state : Fin (table.active depth)) (bit : Bool) :
    cache.childrenEquiv (state,bit) = table.childrenEquiv depth (state,bit) := by
  unfold Table.Cache.childrenEquiv Table.childrenEquiv
  simp only [Equiv.trans_apply,Equiv.sumCongr_apply]
  rw [sum_split_cast cache.leaves_correct]
  apply congrArg (⇑(@finSumFinEquiv (table.leaves depth) (table.active (depth+1))).symm)
  apply Fin.ext
  rfl

def Table.Cache.grow {M : Nat} {table : Table M} :
    (fuel : Nat) → {depth : Nat} → table.Cache depth → Fin (table.active depth) →
      BitProgram (Option (Fin M)) fuel
  | 0,_,_,_ => .pure none
  | fuel+1,_,cache,state => .draw fun bit =>
    match cache.childrenEquiv (state,bit) with
    | .inl leaf => .pure (some (cache.leaf leaf))
    | .inr next => cache.next.grow fuel next

theorem Table.Cache.grow_correct {M : Nat} {table : Table M} (fuel : Nat) {depth : Nat}
    (cache : table.Cache depth) (state : Fin (table.active depth)) :
    cache.grow fuel state = table.grow fuel depth state := by
  induction fuel generalizing depth with
  | zero => rfl
  | succ fuel ih =>
    rw [Table.Cache.grow,Table.grow]
    congr 1
    funext bit
    rw [cache.children_correct]
    cases hc : table.childrenEquiv depth (state,bit) with
    | inl leaf =>
      change BitProgram.pure (some (cache.leaf leaf)) = BitProgram.pure (some (table.leafEquiv depth leaf).val)
      rw [cache.leaf_correct]
    | inr next => exact ih cache.next next

def Table.cachedSampler {M : Nat} (table : Table M) (fuel : Nat) : BitProgram (Option (Fin M)) fuel :=
  (Table.Cache.initial table).grow fuel ⟨0,by rw [table.active_initial]; decide⟩

theorem Table.cachedSampler_correct {M : Nat} (table : Table M) (fuel : Nat) :
    table.cachedSampler fuel = table.sampler fuel := Table.Cache.grow_correct _ _ _

end Stochastic.CategoricalDigits
