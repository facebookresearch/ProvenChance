-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalDDG

@[expose] public section
namespace Stochastic.CategoricalDigits
open scoped BigOperators

noncomputable def Table.queries {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) : ℝ :=
  (BitProgram.evaluation (table.grow fuel depth state)).expect (fun result => (result.2 : ℝ))

noncomputable def Table.querySum {M : Nat} (table : Table M) (fuel depth : Nat) : ℝ :=
  ∑ state, table.queries fuel depth state

theorem Table.querySum_step {M : Nat} (table : Table M) (fuel depth : Nat) :
    table.querySum (fuel+1) depth = (table.active depth : ℝ)+table.querySum fuel (depth+1)/2 := by
  let f : Fin (table.leaves depth) ⊕ Fin (table.active (depth+1)) → ℝ :=
    Sum.elim (fun _ => 0) (fun next => table.queries fuel (depth+1) next)
  have hm : ∀ state bit,
      (BitProgram.evaluation (match table.childrenEquiv depth (state,bit) with
        | .inl leaf => .pure (some (table.leafEquiv depth leaf).val)
        | .inr next => table.grow fuel (depth+1) next)).expect (fun result => (result.2 : ℝ)) =
      f (table.childrenEquiv depth (state,bit)) := by
    intro state bit
    cases h : table.childrenEquiv depth (state,bit) with
    | inl leaf =>
      simp only [f,Sum.elim_inl,BitProgram.evaluation,Program.expect_pure,Nat.cast_zero]
    | inr next => rfl
  have hq : ∀ state, table.queries (fuel+1) depth state =
      1+(f (table.childrenEquiv depth (state,true))+f (table.childrenEquiv depth (state,false)))/2 := by
    intro state
    unfold Table.queries
    rw [Table.grow,BitProgram.queries_draw]
    exact congrArg (fun value : ℝ => 1+value/2)
      (congrArg₂ (fun x y : ℝ => x+y) (hm state true) (hm state false))
  unfold Table.querySum
  simp_rw [hq]
  rw [Finset.sum_add_distrib,← Finset.sum_div]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hs : (∑ state, (f (table.childrenEquiv depth (state,true))+
      f (table.childrenEquiv depth (state,false)))) = ∑ choice, f choice := by
    calc
      _ = ∑ pair : Fin (table.active depth) × Bool, f (table.childrenEquiv depth pair) := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
      _ = _ := (table.childrenEquiv depth).sum_comp f
  rw [hs,Fintype.sum_sum_type]
  simp only [f,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,zero_add]

theorem Table.querySum_series {M : Nat} (table : Table M) (fuel depth : Nat) :
    table.querySum fuel depth = ∑ t ∈ Finset.range fuel, (table.active (depth+t) : ℝ)/(2 : ℝ)^t := by
  induction fuel generalizing depth with
  | zero =>
    simp only [Table.querySum,Table.queries,Table.grow,BitProgram.evaluation,
      Program.expect_pure,Nat.cast_zero,Finset.sum_const_zero,Finset.range_zero,Finset.sum_empty]
  | succ fuel ih =>
    rw [table.querySum_step,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero,pow_zero,div_one]
    conv_rhs => rw [add_comm]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    rw [show depth+1+t = depth+(t+1) by omega,pow_succ]
    ring

noncomputable def Table.expectedQueries {M : Nat} (table : Table M) (fuel : Nat) : ℝ :=
  (BitProgram.evaluation (table.sampler fuel)).expect (fun result => (result.2 : ℝ))

theorem Table.querySum_initial {M : Nat} (table : Table M) (fuel : Nat) :
    table.querySum fuel 0 = table.expectedQueries fuel := by
  unfold Table.querySum Table.expectedQueries Table.sampler Table.queries
  apply Finset.sum_eq_single (s := Finset.univ)
    (f := fun state : Fin (table.active 0) =>
      (BitProgram.evaluation (table.grow fuel 0 state)).expect (fun result => (result.2 : ℝ)))
    ⟨0,by rw [table.active_initial]; decide⟩
  · intro state _ hne
    exfalso
    apply hne
    apply Fin.ext
    have hs : state.val < 1 := state.isLt.trans_le table.active_initial.le
    change state.val = 0
    omega
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem Table.expectedQueries_series {M : Nat} (table : Table M) (fuel : Nat) :
    table.expectedQueries fuel = ∑ t ∈ Finset.range fuel, (table.active t : ℝ)/(2 : ℝ)^t := by
  rw [← table.querySum_initial,table.querySum_series]
  simp only [Nat.zero_add]

/-- A finite budget consumes precisely the same accepted path and query
count when its budget is extended. Unused future bits are never resampled. -/
def Table.observe {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) (bits : Nat → Bool) : Option (Fin M) × Nat :=
  BitProgram.run (table.grow fuel depth state) (fun i => bits i.val)

theorem Table.observe_step {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) (bits : Nat → Bool) :
    table.observe (fuel+1) depth state bits =
      match table.childrenEquiv depth (state,bits 0) with
      | .inl leaf => (some (table.leafEquiv depth leaf).val,1)
      | .inr next => BitProgram.increment (table.observe fuel (depth+1) next (fun n => bits (n+1))) := by
  unfold Table.observe
  rw [Table.grow,BitProgram.run]
  simp only [Fin.val_zero]
  cases h : table.childrenEquiv depth (state,bits 0) <;> rfl

theorem Table.observe_refines {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) (bits : Nat → Bool)
    (h : (table.observe fuel depth state bits).1 ≠ none) :
    table.observe (fuel+1) depth state bits = table.observe fuel depth state bits := by
  induction fuel generalizing depth state bits with
  | zero => exact False.elim (h rfl)
  | succ fuel ih =>
    rw [table.observe_step fuel depth state bits] at h
    rw [table.observe_step (fuel+1) depth state bits,table.observe_step fuel depth state bits]
    cases hc : table.childrenEquiv depth (state,bits 0) with
    | inl leaf => rfl
    | inr next =>
      rw [hc] at h
      change (table.observe fuel (depth+1) next (fun n => bits (n+1))).1 ≠ none at h
      exact congrArg BitProgram.increment (ih (depth+1) next (fun n => bits (n+1)) h)

end Stochastic.CategoricalDigits
