-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitBernoulli
public import Stochastic.Sampling.FloatBernoulli
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-! A bounded fair-bit computation has dyadic atom probabilities. Normalized
Float weights need not be dyadic: even the exactly stored weights 1/4 and 1/2
normalize to 1/3 and 2/3. Thus an exact categorical sampler for arbitrary
Float weights requires an unbounded, almost surely terminating method, or
an explicit failure outcome with a conditional-law guarantee. -/

namespace Stochastic.BitProgram

open scoped ENNReal

theorem uniform_tickets {α : Type*} {n : Nat} (p : BitProgram α n) :
    (program p).law = (Program.uniform (2^n) (Nat.two_pow_pos n)).law.map
      (fun ticket => (run p ((BitBernoulli.numberEquiv n).symm ticket)).1) := by
  rw [← BitBernoulli.number_law,PMF.map_comp]
  have hf : (fun ticket => (run p ((BitBernoulli.numberEquiv n).symm ticket)).1) ∘
      BitBernoulli.numberEquiv n = fun bits => (run p bits).1 := by
    funext bits
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [hf]
  exact (value_law p).symm

theorem uniform_map_atom {α : Type*} (N : Nat) (hN : 0 < N) (f : Fin N → α) (a : α) :
    ((uniformLaw N hN).map f) a =
      (Nat.card {ticket : Fin N // f ticket = a} : ENNReal)/(N : ENNReal) := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [PMF.map_apply,tsum_fintype,uniformLaw_apply,div_eq_mul_inv]
  calc
    _ = ∑ ticket : Fin N, if f ticket = a then (N : ENNReal)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun ticket _ => by
        by_cases h : a = f ticket <;> simp only [eq_comm,h,↓reduceIte])
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,Fintype.card_subtype,nsmul_eq_mul]

theorem atom_dyadic {α : Type*} {n : Nat} (p : BitProgram α n) (a : α) :
    ∃ c : Nat, ((program p).law a).toReal = (c : ℝ)/((2^n : Nat) : ℝ) := by
  classical
  rw [uniform_tickets,Program.law_uniform,uniform_map_atom]
  refine ⟨Nat.card {ticket : Fin (2^n) //
    (run p ((BitBernoulli.numberEquiv n).symm ticket)).1 = a},?_⟩
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast]

theorem no_one_third {α : Type*} {n : Nat} (p : BitProgram α n) (a : α) :
    ((program p).law a).toReal ≠ (1 : ℝ)/3 := by
  intro he
  obtain ⟨c,hc⟩ := atom_dyadic p a
  rw [he] at hc
  have hN : ((2^n : Nat) : ℝ) ≠ 0 := by positivity
  have hcross := (div_eq_div_iff (by norm_num : (3 : ℝ) ≠ 0) hN).mp hc
  have hreal : ((2^n : Nat) : ℝ) = 3*(c : ℝ) := by nlinarith
  have hnat : 2^n = 3*c := by exact_mod_cast hreal
  have hd : 3 ∣ (2^n : Nat) := ⟨c,hnat⟩
  exact (by decide : ¬3 ∣ (2 : Nat)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)

theorem normalized_float_weights :
    Numeric.IEEE.real (0.25 : Float)/
      (Numeric.IEEE.real (0.25 : Float)+Numeric.IEEE.real (0.5 : Float)) = (1 : ℝ)/3 := by
  rw [Numeric.IEEE.real_of_decode (by with_unfolding_all decide :
        Numeric.rationalValue (0.25 : Float) = some (1/4 : ℚ)),
      Numeric.IEEE.real_of_decode (by with_unfolding_all decide :
        Numeric.rationalValue (0.5 : Float) = some (1/2 : ℚ))]
  norm_num

theorem no_bounded_normalized_float {n : Nat} (p : BitProgram Bool n) :
    ((program p).law true).toReal ≠ Numeric.IEEE.real (0.25 : Float)/
      (Numeric.IEEE.real (0.25 : Float)+Numeric.IEEE.real (0.5 : Float)) := by
  rw [normalized_float_weights]
  exact no_one_third p true

end Stochastic.BitProgram
