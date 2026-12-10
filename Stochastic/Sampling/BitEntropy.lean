-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitProgram
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

/-! Entropy is a lower bound on queries for any bounded fair-bit program.
The proof derives each realized output's mass lower bound from the program's
coin branches. It does not assume that output paths have equal lengths or
that each value has only one leaf. -/

namespace Stochastic.BitProgram

open MeasureTheory
open scoped BigOperators ENNReal

variable {α β : Type*} {n : Nat}

theorem program_draw (next : Bool → BitProgram α n) :
    program (.draw next) = Program.coin.bind (fun bit => program (next bit)) := by
  simp only [program,evaluation,Program.map_bind,Program.map_comp,Function.comp_def,increment]

theorem program_draw_mass (next : Bool → BitProgram α n) (value : α) :
    (program (.draw next)).law value =
      ((program (next true)).law value+(program (next false)).law value)/2 := by
  rw [program_draw,Program.law_bind,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  simp only [EntropyBits.coin_mass,div_eq_mul_inv]
  ring

/-- A realized path with `q` queries supplies at least `2⁻q` of its
output's mass, including when other leaves return the same output. -/
theorem realized_mass (p : BitProgram α n) (bits : Fin n → Bool) :
    ((2 : ENNReal)⁻¹)^(run p bits).2 ≤ (program p).law (run p bits).1 := by
  induction p with
  | pure value =>
    simp only [run,program,evaluation,Program.map_pure,Program.law_pure,PMF.pure_apply_self,pow_zero,le_refl]
  | draw next ih =>
    simp only [run,increment]
    rw [program_draw_mass,pow_succ,div_eq_mul_inv]
    have hbranch := ih (bits 0) (Fin.tail bits)
    have hsum : (program (next (bits 0))).law (run (next (bits 0)) (Fin.tail bits)).1 ≤
        (program (next true)).law (run (next (bits 0)) (Fin.tail bits)).1+
        (program (next false)).law (run (next (bits 0)) (Fin.tail bits)).1 := by
      cases bits 0
      · exact le_add_of_nonneg_left (by positivity)
      · exact le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right (hbranch.trans hsum) (by positivity)

noncomputable def information (law : PMF α) (value : α) : ℝ :=
  -Real.log (law value).toReal/Real.log 2

theorem information_nonnegative (law : PMF α) (value : α) : 0 ≤ information law value := by
  have hm : (law value).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono (by norm_num : (1 : ENNReal) ≠ ∞) (law.coe_le_one value)
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg hm))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem queries_draw (next : Bool → BitProgram α n) :
    (evaluation (.draw next)).expect (fun result => (result.2 : ℝ)) =
      1+((evaluation (next true)).expect (fun result => (result.2 : ℝ))+
        (evaluation (next false)).expect (fun result => (result.2 : ℝ)))/2 := by
  rw [evaluation,Program.expect_bind,Rademacher.coin_expect]
  simp only [Program.expect_map,increment,Nat.cast_add,Nat.cast_one,
    Program.expect_add,Program.expect_const]
  ring

theorem realized_information (p : BitProgram α n) (bits : Fin n → Bool) :
    information (program p).law (run p bits).1 ≤ ((run p bits).2 : ℝ) := by
  have hmass := ENNReal.toReal_mono ((program p).law.apply_ne_top (run p bits).1) (realized_mass p bits)
  simp only [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat] at hmass
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) _) hmass
  rw [Real.log_pow,Real.log_inv] at hlog
  unfold information
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  linarith

theorem expect_of_map_law [MeasurableSpace β] [MeasurableSingletonClass β]
    (source : Program α) (f : α → β) (target : Program β) (h : source.law.map f = target.law)
    (g : β → ℝ) : target.expect g = source.expect (g ∘ f) := by
  calc
    _ = (source.map f).expect g := by
      rw [Program.expect_eq_integral,Program.expect_eq_integral,Program.law_map,h]
    _ = _ := Program.expect_map _ _ _

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Base-two Shannon entropy, defined by expectation of self-information.
Finite laws admit the usual explicit finite sum below. -/
noncomputable def entropy (law : PMF α) : ℝ := ∫ value, information law value ∂law.toMeasure

omit [MeasurableSingletonClass α] in
theorem entropy_nonnegative (law : PMF α) : 0 ≤ entropy law :=
  MeasureTheory.integral_nonneg (information_nonnegative law)

theorem entropy_sum [Fintype α] (law : PMF α) :
    entropy law = ∑ value : α, (law value).toReal*information law value := by
  rw [entropy,PMF.integral_eq_sum]
  simp only [smul_eq_mul]

theorem entropy_program (p : Program α) : entropy p.law = p.expect (information p.law) :=
  (Program.expect_eq_integral _ _).symm

/-- The lower bound applies to every bounded fair-bit procedure, including
procedures that merge leaves or stop at data-dependent query counts. -/
theorem entropy_le_queries (p : BitProgram α n) :
    entropy (program p).law ≤ (evaluation p).expect (fun result => (result.2 : ℝ)) := by
  rw [entropy_program]
  have hv := expect_of_map_law (Program.iid n Program.coin) (fun bits => (run p bits).1)
    (program p) (value_law p) (information (program p).law)
  have hc := expect_of_map_law (Program.iid n Program.coin) (run p)
    (evaluation p) (law p) (fun result => (result.2 : ℝ))
  rw [hv,hc]
  exact Program.expect_mono _ (fun bits => realized_information p bits)

end Stochastic.BitProgram
