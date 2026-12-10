-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.CyclicMax
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.Basic
@[expose] public section

namespace Stochastic.AffineQuadraticCharacter
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

noncomputable def character (x : ZMod p) : ℝ := quadraticChar (ZMod p) x
noncomputable def data (x : ZMod p) : ℝ := (character p x+1)/2

theorem character_zero : character p 0=0 := by
  simp [character]

theorem character_mul (a b : ZMod p) : character p (a*b)=character p a*character p b := by
  simp only [character,map_mul,Int.cast_mul]

theorem character_square {a : ZMod p} (nonzero : a≠0) : (character p a)^2=1 := by
  unfold character
  exact_mod_cast (quadraticChar_sq_one nonzero)

theorem character_sum (odd : p≠2) : (∑ x : ZMod p,character p x)=0 := by
  have zero := quadraticChar_sum_zero (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using odd)
  unfold character
  exact_mod_cast zero

theorem data_range (x : ZMod p) : 0≤data p x ∧ data p x≤1 := by
  by_cases zero : x=0
  · subst x
    norm_num [data,character_zero]
  · rcases quadraticChar_dichotomy zero with positive | negative
    · norm_num [data,character,positive]
    · norm_num [data,character,negative]

theorem character_square_sum : (∑ x : ZMod p,(character p x)^2)=(p : ℝ)-1 := by
  have pointwise : ∀ x : ZMod p,(character p x)^2=1-(if x=0 then 1 else 0 : ℝ) := by
    intro x
    by_cases zero : x=0
    · subst x
      simp [character_zero]
    · simp only [ite_eq_right zero,sub_zero]
      exact character_square p zero
  calc
    (∑ x : ZMod p,(character p x)^2)=∑ x : ZMod p,(1-(if x=0 then 1 else 0 : ℝ)) :=
      Finset.sum_congr rfl (fun x _ => pointwise x)
    _=(p : ℝ)-1 := by simp [Finset.sum_sub_distrib]

theorem data_sum (odd : p≠2) : (∑ x : ZMod p,data p x)=(p : ℝ)/2 := by
  change (∑ x : ZMod p,(character p x+1)/2)=(p : ℝ)/2
  rw [← Finset.sum_div,Finset.sum_add_distrib,character_sum p odd]
  simp

theorem data_mean (odd : p≠2) : (∑ x : ZMod p,data p x)/(p : ℝ)=1/2 := by
  have nonzero : (p : ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [data_sum p odd]
  field_simp

theorem data_variance (odd : p≠2) :
    (∑ x : ZMod p,(data p x-(∑ y : ZMod p,data p y)/(p : ℝ))^2)/(p : ℝ)=
      ((p : ℝ)-1)/(4*(p : ℝ)) := by
  rw [data_mean p odd]
  have pointwise : ∀ x : ZMod p,(data p x-1/2)^2=(character p x)^2/4 := by
    intro x
    unfold data
    ring
  rw [Finset.sum_congr rfl (fun x _ => pointwise x),← Finset.sum_div,character_square_sum]
  ring

theorem fin_equiv_cast (i : Fin p) : ZMod.finEquiv p i=(i.val : ZMod p) := by
  rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p i)]
  congr 1
  cases p with
  | zero => exact Fin.elim0 i
  | succ p => rfl

theorem character_range_sum (odd : p≠2) :
    (∑ i ∈ Finset.range p,character p (i : ZMod p))=0 := by
  calc
    (∑ i ∈ Finset.range p,character p (i : ZMod p))=
        ∑ i : Fin p,character p (i.val : ZMod p) := (Fin.sum_univ_eq_sum_range _ p).symm
    _=∑ i : Fin p,character p (ZMod.finEquiv p i) :=
      Finset.sum_congr rfl (fun i _ => congrArg (character p) (fin_equiv_cast p i).symm)
    _=∑ x : ZMod p,character p x := (ZMod.finEquiv p).toEquiv.sum_comp (character p)
    _=0 := character_sum p odd

theorem character_period (i : Nat) : character p ((i+p : Nat) : ZMod p)=character p (i : ZMod p) := by
  simp only [Nat.cast_add,ZMod.natCast_self,add_zero]

end Stochastic.AffineQuadraticCharacter
