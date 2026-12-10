-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric

@[expose] public section

namespace Stochastic

universe u v

open MeasureTheory
open scoped BigOperators ENNReal

/-- Operations needed for a gradient step, with no asserted Float field laws. -/
structure GradientOps (α : Type u) where
  zero : α
  sub : α → α → α
  divideByNat : α → Nat → α

namespace GradientOps

def field (α : Type u) [Field α] : GradientOps α := ⟨0, (· - ·), fun x n => x / (n : α)⟩
def rational : GradientOps ℚ := field ℚ
noncomputable def real : GradientOps ℝ := field ℝ
def floating : GradientOps Float := ⟨0.0, (· - ·), fun x n => x / n.toFloat⟩
def audited : GradientOps Input.Number :=
  ⟨⟨0, 0.0⟩, fun a b => ⟨a.rational - b.rational, a.floating - b.floating⟩,
    fun a n => ⟨a.rational / (n : ℚ), a.floating / n.toFloat⟩⟩

structure Hom {α : Type u} {β : Type v} (source : GradientOps α) (target : GradientOps β)
    (f : α → β) : Prop where
  map_sub : ∀ a b, f (source.sub a b) = target.sub (f a) (f b)
  map_divide : ∀ a n, f (source.divideByNat a n) = target.divideByNat (f a) n

theorem rational_real_hom : Hom rational real (fun x : ℚ => (x : ℝ)) := by
  constructor <;> intros <;> simp [rational, real, field]

theorem audited_rational_hom : Hom audited rational Input.Number.rational :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem audited_floating_hom : Hom audited floating Input.Number.floating :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end GradientOps

namespace SGD

/-- For quadratic loss `(x-y)^2/2`, the stochastic gradient is `x-y`.
The step size at iteration `k` is `1/(k+1)`. -/
def step {α : Type u} {m : Nat} (ops : GradientOps α) (data : Fin m → α)
    (state : Nat × α) (i : Fin m) : Nat × α :=
  (state.1 + 1, ops.sub state.2
    (ops.divideByNat (ops.sub state.2 (data i)) (state.1 + 1)))

def estimate {α : Type u} (ops : GradientOps α) (n m : Nat) (hm : 0 < m)
    (data : Fin m → α) (initial : α) : Program α :=
  (Program.foldSamples n (Program.uniform m hm) (step ops data) (0, initial)).map Prod.snd

theorem estimate_map {α : Type u} {β : Type v}
    (source : GradientOps α) (target : GradientOps β) (f : α → β)
    (h : GradientOps.Hom source target f) (n m : Nat) (hm : 0 < m)
    (data : Fin m → α) (initial : α) :
    (estimate source n m hm data initial).map f =
      estimate target n m hm (f ∘ data) (f initial) := by
  unfold estimate
  rw [Program.map_comp]
  have hs (state : Nat × α) (i : Fin m) :
      (state.1 + 1, f ((step source data state i).2)) =
        step target (f ∘ data) (state.1, f state.2) i := by
    simp [step, h.map_sub, h.map_divide]
  have hf := Program.foldSamples_map n (Program.uniform m hm) (step source data)
    (step target (f ∘ data)) (fun state : Nat × α => (state.1, f state.2))
    (by intro state i; exact hs state i) (0, initial)
  rw [show (f ∘ Prod.snd) = Prod.snd ∘ (fun state : Nat × α => (state.1, f state.2)) from rfl,
    ← Program.map_comp, hf]

private theorem weighted_step {R : Type*} [Field R] [CharZero R] (k : Nat) (x y : R) :
    ((k + 1 : Nat) : R) * (x - (x-y) / ((k + 1 : Nat) : R)) = (k : R) * x + y := by
  have hk : ((k + 1 : Nat) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast at hk ⊢
  field_simp
  ring

theorem weighted_fold {R : Type*} [Field R] [CharZero R] {m : Nat}
    (data : Fin m → R) (n : Nat) (initial : Nat × R) (indices : Fin n → Fin m) :
    ((initial.1 + n : Nat) : R) *
        (Program.foldValues (step (GradientOps.field R) data) n initial indices).2 =
      (initial.1 : R) * initial.2 + ∑ i, data (indices i) := by
  induction n generalizing initial with
  | zero => simp [Program.foldValues]
  | succ n ih =>
    have hc : initial.1 + (n+1) = (initial.1 + 1) + n := by omega
    simp only [Program.foldValues]
    rw [hc]
    change (((step (GradientOps.field R) data initial (indices 0)).1 + n : Nat) : R) *
      (Program.foldValues (step (GradientOps.field R) data) n
        (step (GradientOps.field R) data initial (indices 0)) (Fin.tail indices)).2 = _
    rw [ih]
    simp only [step, GradientOps.field]
    rw [weighted_step, Fin.sum_univ_succ]
    simp only [Fin.tail]
    ring

private theorem fold_sum {R : Type*} [AddCommMonoid R] {m : Nat} (data : Fin m → R)
    (n : Nat) (initial : R) (indices : Fin n → Fin m) :
    Program.foldValues (fun total i => total + data i) n initial indices =
      initial + ∑ i, data (indices i) := by
  induction n generalizing initial with
  | zero => simp [Program.foldValues]
  | succ n ih => simp [Program.foldValues, ih, Fin.sum_univ_succ, add_assoc]

theorem fold_add_sum {R : Type*} [AddCommMonoid R] {m : Nat} (data : Fin m → R)
    (n : Nat) (initial : R) (indices : Fin n → Fin m) :
    Program.foldValues (fun total i => total + data i) n initial indices =
      initial + ∑ i, data (indices i) := fold_sum data n initial indices

/-- A deterministic sample vector gives the same quadratic SGD reference as
its arithmetic mean. This theorem makes no independence assumption. -/
theorem fold_field_eq_mean {R : Type*} [Field R] [CharZero R] {m : Nat}
    (data : Fin m → R) (n : Nat) (hn : 0 < n) (initial : R) (indices : Fin n → Fin m) :
    (Program.foldValues (step (GradientOps.field R) data) n (0, initial) indices).2 =
      (∑ i, data (indices i)) / (n : R) := by
  have h := weighted_fold data n (0, initial) indices
  simp only [zero_add, Nat.cast_zero, zero_mul, zero_add] at h
  have hnR : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply (eq_div_iff hnR).mpr
  simpa only [mul_comm] using h

/-- The equivalence is proved about the actual iterative program. Float steps
keep their original arithmetic order and are related only by projection. -/
theorem field_eq_mean {R : Type*} [Field R] [CharZero R] (n : Nat) (hn : 0 < n)
    (m : Nat) (hm : 0 < m) (data : Fin m → R) (initial : R) :
    estimate (GradientOps.field R) n m hm data initial =
      sampleMean (⟨0, (· + ·), fun x n => x / (n : R)⟩ : MeanOps R) n hn m hm data := by
  unfold estimate sampleMean
  rw [Program.foldSamples_eq_map_iid, Program.foldSamples_eq_map_iid,
    Program.map_comp, Program.map_comp]
  congr 1
  funext indices
  have h := weighted_fold data n (0, initial) indices
  simp only [zero_add, Nat.cast_zero, zero_mul, zero_add] at h
  have hnR : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa [Function.comp_def, fold_sum] using (eq_div_iff hnR).mpr (by simpa [mul_comm] using h)

theorem real_eq_mean (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) (initial : ℝ) :
    estimate GradientOps.real n m hm data initial = sampleMean MeanOps.real n hn m hm data :=
  field_eq_mean n hn m hm data initial

theorem rational_eq_mean (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (initial : ℚ) :
    estimate GradientOps.rational n m hm data initial = sampleMean MeanOps.rational n hn m hm data :=
  field_eq_mean n hn m hm data initial

noncomputable def risk {m : Nat} (data : Fin m → ℝ) (x : ℝ) : ℝ :=
  populationMean (fun i => (x - data i)^2) / 2

theorem risk_decomposition {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) (x : ℝ) :
    risk data x = ((x - populationMean data)^2 + populationVariance data) / 2 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hc : (∑ i, (data i - populationMean data)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, populationMean]
    field_simp
    ring
  have hp (i : Fin m) : (x-data i)^2 = (x-populationMean data)^2 +
      (data i-populationMean data)^2 - (2*(x-populationMean data))*(data i-populationMean data) := by
    ring
  have hs : (∑ i, (x-data i)^2) = (m : ℝ)*(x-populationMean data)^2 +
      ∑ i, (data i-populationMean data)^2 := by
    simp_rw [hp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
    simp
  change (∑ i, (x-data i)^2) / (m : ℝ) / 2 =
    ((x-populationMean data)^2 + (∑ i, (data i-populationMean data)^2) / (m : ℝ)) / 2
  rw [hs]
  field_simp

theorem risk_minimized {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) (x : ℝ) :
    risk data (populationMean data) ≤ risk data x := by
  rw [risk_decomposition hm, risk_decomposition hm]
  nlinarith [sq_nonneg (x - populationMean data)]

theorem risk_minimizer_unique {m : Nat} (hm : 0 < m) (data : Fin m → ℝ) (x : ℝ)
    (h : risk data x = risk data (populationMean data)) : x = populationMean data := by
  rw [risk_decomposition hm, risk_decomposition hm] at h
  nlinarith [sq_nonneg (x - populationMean data)]

theorem chebyshev (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) (initial ε : ℝ) (hε : 0 < ε) :
    (estimate GradientOps.real n m hm data initial).law.toMeasure
        {x | ε ≤ |x - populationMean data|} ≤
      ENNReal.ofReal (populationVariance data / ((n : ℝ) * ε^2)) := by
  rw [real_eq_mean n hn]
  exact sampleMean_chebyshev n hn m hm data ε hε

end SGD
end Stochastic
