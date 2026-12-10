-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalDigits
public import Mathlib.Data.Finset.Sort

@[expose] public section
/-! A rational categorical DDG sampler with early leaf emission. The
full bounded program has exact accepted-atom masses, exact failure mass,
and a uniform error bound for every fuel value. -/

namespace Stochastic.CategoricalDigits
open scoped BigOperators ENNReal

theorem Table.size_positive {M : Nat} (table : Table M) : 0 < M := by
  by_contra h
  have hz : M = 0 := by omega
  subst M
  have hn := table.normalized
  simp only [Finset.univ_eq_empty,Finset.sum_empty] at hn
  have := table.positive
  omega

theorem Table.active_bound {M : Nat} (table : Table M) (depth : Nat) :
    table.active depth < M := by
  have hs : (∑ i, table.residue depth i) < ∑ _ : Fin M, table.denominator := by
    apply Finset.sum_lt_sum
    · intro i _
      exact (table.residue_lt depth i).le
    · exact ⟨⟨0,table.size_positive⟩,Finset.mem_univ _,table.residue_lt depth _⟩
  rw [table.residue_sum] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  have := table.positive
  nlinarith

def Table.leafSet {M : Nat} (table : Table M) (depth : Nat) : Finset (Fin M) :=
  Finset.univ.filter fun i => table.digit depth i = 1

theorem Table.leaf_card {M : Nat} (table : Table M) (depth : Nat) :
    (table.leafSet depth).card = table.leaves depth := by
  unfold Table.leafSet Table.leaves
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hd := table.digit_bound depth i
  by_cases h : table.digit depth i = 1
  · simp only [h,↓reduceIte]
  · have hz : table.digit depth i = 0 := by omega
    rw [hz]
    decide

def Table.leafEquiv {M : Nat} (table : Table M) (depth : Nat) :
    Fin (table.leaves depth) ≃ (table.leafSet depth) :=
  (table.leafSet depth).orderIsoOfFin (table.leaf_card depth) |>.toEquiv

def bitFinEquiv : Bool ≃ Fin 2 where
  toFun bit := ⟨bit.toNat,by cases bit <;> decide⟩
  invFun i := decide (i.val = 1)
  left_inv bit := by cases bit <;> rfl
  right_inv i := by fin_cases i <;> rfl

def Table.childrenEquiv {M : Nat} (table : Table M) (depth : Nat) :
    (Fin (table.active depth) × Bool) ≃
      (Fin (table.leaves depth) ⊕ Fin (table.active (depth+1))) :=
  (Equiv.prodCongr (Equiv.refl _) bitFinEquiv).trans <|
    finProdFinEquiv.trans <|
      (finCongr (by have := table.branch_conservation depth; omega)).trans
        finSumFinEquiv.symm

def Table.grow {M : Nat} (table : Table M) :
    (fuel depth : Nat) → Fin (table.active depth) → BitProgram (Option (Fin M)) fuel
  | 0,_,_ => .pure none
  | fuel+1,depth,state => .draw fun bit =>
      match table.childrenEquiv depth (state,bit) with
      | .inl leaf => .pure (some (table.leafEquiv depth leaf).val)
      | .inr next => table.grow fuel (depth+1) next

def Table.sampler {M : Nat} (table : Table M) (fuel : Nat) : BitProgram (Option (Fin M)) fuel :=
  table.grow fuel 0 ⟨0,by rw [table.active_initial]; decide⟩


noncomputable def Table.mass {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) (value : Option (Fin M)) : ℝ :=
  ((BitProgram.program (table.grow fuel depth state)).law value).toReal

theorem Table.mass_step {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) (value : Option (Fin M)) :
    table.mass (fuel+1) depth state value =
      ((BitProgram.program (match table.childrenEquiv depth (state,true) with
        | .inl leaf => .pure (some (table.leafEquiv depth leaf).val)
        | .inr next => table.grow fuel (depth+1) next)).law value).toReal/2+
      ((BitProgram.program (match table.childrenEquiv depth (state,false) with
        | .inl leaf => .pure (some (table.leafEquiv depth leaf).val)
        | .inr next => table.grow fuel (depth+1) next)).law value).toReal/2 := by
  unfold Table.mass
  rw [Table.grow,BitProgram.program_draw_mass,ENNReal.toReal_div,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_ofNat]
  ring

noncomputable def Table.massSum {M : Nat} (table : Table M) (fuel depth : Nat)
    (value : Option (Fin M)) : ℝ := ∑ state, table.mass fuel depth state value

noncomputable def Table.leafMass {M : Nat} (table : Table M) (depth : Nat)
    (leaf : Fin (table.leaves depth)) (value : Option (Fin M)) : ℝ :=
  if some (table.leafEquiv depth leaf).val = value then 1 else 0

theorem Table.massSum_step {M : Nat} (table : Table M) (fuel depth : Nat)
    (value : Option (Fin M)) :
    table.massSum (fuel+1) depth value =
      ((∑ leaf, table.leafMass depth leaf value)+table.massSum fuel (depth+1) value)/2 := by
  let f : Fin (table.leaves depth) ⊕ Fin (table.active (depth+1)) → ℝ :=
    Sum.elim (fun leaf => table.leafMass depth leaf value)
      (fun next => table.mass fuel (depth+1) next value)
  have hm : ∀ state bit,
      ((BitProgram.program (match table.childrenEquiv depth (state,bit) with
        | .inl leaf => .pure (some (table.leafEquiv depth leaf).val)
        | .inr next => table.grow fuel (depth+1) next)).law value).toReal =
      f (table.childrenEquiv depth (state,bit)) := by
    intro state bit
    cases h : table.childrenEquiv depth (state,bit) with
    | inl leaf =>
      change ((PMF.pure (some (table.leafEquiv depth leaf).val)) value).toReal =
        if some (table.leafEquiv depth leaf).val = value then 1 else 0
      rw [PMF.pure_apply]
      by_cases he : value = some (table.leafEquiv depth leaf).val
      · rw [ite_eq_left he,ite_eq_left he.symm]
        rfl
      · rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
        rfl
    | inr next => rfl
  unfold Table.massSum
  simp_rw [table.mass_step,hm]
  norm_num only [Nat.cast_ofNat]
  simp_rw [← add_div]
  rw [← Finset.sum_div]
  have hs : (∑ state, (f (table.childrenEquiv depth (state,true))+
      f (table.childrenEquiv depth (state,false)))) = ∑ choice, f choice := by
    calc
      _ = ∑ pair : Fin (table.active depth) × Bool, f (table.childrenEquiv depth pair) := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
      _ = _ := (table.childrenEquiv depth).sum_comp f
  rw [hs,Fintype.sum_sum_type]
  rfl


theorem Table.leafMass_none {M : Nat} (table : Table M) (depth : Nat) :
    (∑ leaf, table.leafMass depth leaf none) = 0 := by
  simp only [Table.leafMass,Option.some_ne_none,↓reduceIte,Finset.sum_const_zero]

theorem Table.leafMass_some {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) :
    (∑ leaf, table.leafMass depth leaf (some i)) = (table.digit depth i : ℝ) := by
  have he := (table.leafEquiv depth).sum_comp
    (fun leaf : table.leafSet depth => if leaf.val = i then (1 : ℝ) else 0)
  simp only [Table.leafMass,Option.some.injEq] at ⊢
  rw [he]
  rw [Finset.sum_coe_sort_eq_attach,
    Finset.sum_attach _ (fun j : Fin M => if j = i then (1 : ℝ) else 0),Finset.sum_ite_eq']
  simp only [Table.leafSet,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : table.digit depth i = 1
  · rw [ite_eq_left h,h]
    norm_num
  · have hz : table.digit depth i = 0 := by have := table.digit_bound depth i; omega
    rw [ite_eq_right h,hz]
    norm_num

theorem Table.massSum_some {M : Nat} (table : Table M) (fuel depth : Nat) (i : Fin M) :
    table.massSum fuel depth (some i) =
      (table.quotient (depth+fuel) i : ℝ)/(2 : ℝ)^fuel-(table.quotient depth i : ℝ) := by
  induction fuel generalizing depth with
  | zero =>
    simp only [Table.massSum,Table.mass,Table.grow,BitProgram.program,
      BitProgram.evaluation,Program.map_pure,Program.law_pure,PMF.pure_apply,
      Option.some_ne_none,↓reduceIte,ENNReal.toReal_zero,Finset.sum_const_zero,
      Nat.add_zero,pow_zero,div_one,sub_self]
  | succ fuel ih =>
    rw [table.massSum_step,table.leafMass_some,ih,table.quotient_next]
    rw [show depth+1+fuel = depth+(fuel+1) by omega,pow_succ]
    push_cast
    field_simp
    ring

theorem Table.massSum_none {M : Nat} (table : Table M) (fuel depth : Nat) :
    table.massSum fuel depth none = (table.active (depth+fuel) : ℝ)/(2 : ℝ)^fuel := by
  induction fuel generalizing depth with
  | zero =>
    simp only [Table.massSum,Table.mass,Table.grow,BitProgram.program,
      BitProgram.evaluation,Program.map_pure,Program.law_pure,PMF.pure_apply_self,
      ENNReal.toReal_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.add_zero,pow_zero,div_one]
  | succ fuel ih =>
    rw [table.massSum_step,table.leafMass_none,ih,zero_add,
      show depth+1+fuel = depth+(fuel+1) by omega,pow_succ]
    ring


theorem Table.massSum_initial {M : Nat} (table : Table M) (fuel : Nat) (value : Option (Fin M)) :
    table.massSum fuel 0 value =
      ((BitProgram.program (table.sampler fuel)).law value).toReal := by
  unfold Table.massSum Table.sampler Table.mass
  apply Finset.sum_eq_single (s := Finset.univ)
    (f := fun state : Fin (table.active 0) =>
      ((BitProgram.program (table.grow fuel 0 state)).law value).toReal)
    ⟨0,by rw [table.active_initial]; decide⟩
  · intro state _ hne
    exfalso
    apply hne
    apply Fin.ext
    have hs : state.val < 1 := state.isLt.trans_le (table.active_initial.le)
    change state.val = 0
    omega
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem Table.quotient_initial {M : Nat} (table : Table M) (i : Fin M) :
    table.quotient 0 i = 0 := by
  unfold Table.quotient
  rw [Nat.pow_zero,Nat.one_mul]
  exact Nat.div_eq_of_lt (table.proper i)

/-- Every accepted atom has its exact DDG-prefix mass. There is no
conditioning on success or replacement of the normalized target. -/
theorem Table.accepted_mass {M : Nat} (table : Table M) (fuel : Nat) (i : Fin M) :
    ((BitProgram.program (table.sampler fuel)).law (some i)).toReal =
      (table.quotient fuel i : ℝ)/(2 : ℝ)^fuel := by
  rw [← table.massSum_initial,table.massSum_some,Nat.zero_add,table.quotient_initial,Nat.cast_zero,sub_zero]

/-- Exact finite-budget failure probability for the actual bit-query tree. -/
theorem Table.failure_mass {M : Nat} (table : Table M) (fuel : Nat) :
    ((BitProgram.program (table.sampler fuel)).law none).toReal =
      (table.active fuel : ℝ)/(2 : ℝ)^fuel := by
  rw [← table.massSum_initial,table.massSum_none,Nat.zero_add]

theorem Table.failure_bound {M : Nat} (table : Table M) (fuel : Nat) :
    ((BitProgram.program (table.sampler fuel)).law none).toReal ≤
      ((M-1 : Nat) : ℝ)/(2 : ℝ)^fuel := by
  rw [table.failure_mass]
  apply div_le_div_of_nonneg_right
  · have hn : table.active fuel ≤ M-1 := by have := table.active_bound fuel; omega
    exact_mod_cast hn
  · positivity

theorem Table.accepted_deficit {M : Nat} (table : Table M) (fuel : Nat) (i : Fin M) :
    0 ≤ (table.weights i : ℝ)/(table.denominator : ℝ)-
      ((BitProgram.program (table.sampler fuel)).law (some i)).toReal ∧
    (table.weights i : ℝ)/(table.denominator : ℝ)-
      ((BitProgram.program (table.sampler fuel)).law (some i)).toReal < (1 : ℝ)/2^fuel := by
  rw [table.accepted_mass]
  have hN : (0 : ℝ) < table.denominator := by exact_mod_cast table.positive
  have hp : (0 : ℝ) < 2^fuel := by positivity
  have hn : table.residue fuel i+table.denominator*table.quotient fuel i =
      2^fuel*table.weights i := Nat.mod_add_div _ _
  have he : (table.residue fuel i : ℝ)+(table.denominator : ℝ)*(table.quotient fuel i : ℝ) =
      (2 : ℝ)^fuel*(table.weights i : ℝ) := by exact_mod_cast hn
  have hd : (table.weights i : ℝ)/(table.denominator : ℝ)-
      (table.quotient fuel i : ℝ)/(2 : ℝ)^fuel =
      (table.residue fuel i : ℝ)/((table.denominator : ℝ)*(2 : ℝ)^fuel) := by
    field_simp
    nlinarith
  rw [hd]
  refine ⟨div_nonneg (by positivity) (mul_pos hN hp).le,?_⟩
  apply (div_lt_div_iff₀ (mul_pos hN hp) hp).mpr
  have hr : (table.residue fuel i : ℝ) < table.denominator := by
    exact_mod_cast table.residue_lt fuel i
  nlinarith

end Stochastic.CategoricalDigits
