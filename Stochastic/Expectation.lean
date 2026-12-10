-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Law
public import Stochastic.Measurability
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace Stochastic.Program

open MeasureTheory
open scoped BigOperators

variable {α β E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Finite expectation directly follows the executable program's branching.
It also applies to result types without a global measurable structure. -/
noncomputable def expect (p : Program α) (f : α → E) : E := match p with
  | .pure a => f a
  | .draw n _ next => (n : ℝ)⁻¹ • ∑ i, (next i).expect f

@[simp] theorem expect_pure (a : α) (f : α → E) : (pure a).expect f = f a := rfl

@[simp] theorem expect_draw (n : Nat) (hn : 0 < n) (next : Fin n → Program α) (f : α → E) :
    (draw n hn next).expect f = (n : ℝ)⁻¹ • ∑ i, (next i).expect f := rfl

@[simp] theorem expect_uniform (n : Nat) (hn : 0 < n) (f : Fin n → E) :
    (Program.uniform n hn).expect f = (n : ℝ)⁻¹ • ∑ i, f i := rfl

@[simp] theorem expect_const (p : Program α) (e : E) : p.expect (fun _ => e) = e := by
  induction p with
  | pure a => rfl
  | draw n hn next ih =>
    simp only [expect_draw, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

@[simp] theorem expect_bind (p : Program α) (next : α → Program β) (f : β → E) :
    (p.bind next).expect f = p.expect (fun a => (next a).expect f) := by
  induction p with
  | pure a => rfl
  | draw n hn choices ih => simp only [draw_bind, expect_draw, ih]

@[simp] theorem expect_map (p : Program α) (g : α → β) (f : β → E) :
    (p.map g).expect f = p.expect (fun a => f (g a)) := by
  simp only [map, expect_bind, expect_pure]

theorem expect_add (p : Program α) (f g : α → E) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  induction p with
  | pure a => rfl
  | draw n hn next ih => simp only [expect_draw, ih, Finset.sum_add_distrib, smul_add]

theorem expect_neg (p : Program α) (f : α → E) :
    p.expect (fun a => -f a) = -p.expect f := by
  induction p with
  | pure a => rfl
  | draw n hn next ih => simp only [expect_draw, ih, Finset.sum_neg_distrib, smul_neg]

theorem expect_sub (p : Program α) (f g : α → E) :
    p.expect (fun a => f a - g a) = p.expect f - p.expect g := by
  simp only [sub_eq_add_neg, expect_add, expect_neg]

theorem expect_smul (p : Program α) (r : ℝ) (f : α → E) :
    p.expect (fun a => r • f a) = r • p.expect f := by
  induction p with
  | pure a => rfl
  | draw n hn next ih =>
    simp only [expect_draw, ih, ← Finset.smul_sum, smul_smul, mul_comm r]

theorem expect_mul (p : Program α) (r : ℝ) (f : α → ℝ) :
    p.expect (fun a => r * f a) = r * p.expect f := expect_smul p r f

theorem expect_sum {ι : Type*} (p : Program α) (s : Finset ι) (f : ι → α → E) :
    p.expect (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, p.expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, expect_add, ih]

theorem expect_mono (p : Program α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    p.expect f ≤ p.expect g := by
  induction p with
  | pure a => exact h a
  | draw n hn next ih =>
    simp only [expect_draw, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ih i)) (by positivity)

theorem expect_nonneg (p : Program α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ p.expect f := by
  simpa only [expect_const] using p.expect_mono h

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem expect_inner_right (p : Program α) (f : α → F) (y : F) :
    p.expect (fun a => inner ℝ (f a) y) = inner ℝ (p.expect f) y := by
  induction p with
  | pure a => rfl
  | draw n hn next ih =>
    simp only [expect_draw, ih, smul_eq_mul, inner_smul_left, sum_inner,
      RCLike.conj_to_real]

end Inner

section Integral

variable [MeasurableSpace α] [MeasurableSingletonClass α]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSingletonClass α] in
theorem draw_measure (n : Nat) (hn : 0 < n) (next : Fin n → Program α) :
    (Program.draw n hn next).law.toMeasure =
      ∑ i : Fin n, (n : ENNReal)⁻¹ • (next i).law.toMeasure := by
  ext s hs
  simp only [law_draw, PMF.toMeasure_bind_apply _ _ _ hs, tsum_fintype,
    uniformLaw_apply, sum_apply, smul_apply, smul_eq_mul]

/-- The finite expectation used in optimization is exactly expectation under
the program's normalized probability law, including adaptive continuations. -/
theorem expect_eq_integral (p : Program α) (f : α → F) :
    p.expect f = ∫ a, f a ∂p.law.toMeasure := by
  induction p with
  | pure a => simp only [expect_pure, law_pure, PMF.toMeasure_pure, integral_dirac]
  | draw n hn next ih =>
    rw [draw_measure, integral_finsetSum_measure
      (fun i _ => (integrable_law (next i) f).smul_measure (by finiteness))]
    simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      expect_draw, ← ih, ← Finset.smul_sum]

end Integral

end Stochastic.Program
