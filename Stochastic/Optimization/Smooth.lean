-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace Stochastic.Optimization

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient represents the objective's Fréchet derivative. Smooth
objectives need not be convex; descent and moments refer to the same finite
gradient oracle used by the implementation. -/
structure SmoothOracle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  objective : E → ℝ
  gradient : E → E
  gradient_correct : ∀ x, HasFDerivAt objective (innerSL ℝ (gradient x)) x
  oracle : Nat → E → Program E
  lipschitz : ℝ
  lipschitz_nonneg : 0 ≤ lipschitz
  lower : ℝ
  bounded_below : ∀ x, lower ≤ objective x
  moment : ℝ
  moment_nonneg : 0 ≤ moment
  unbiased : ∀ k x, (oracle k x).expect id = gradient x
  second_moment : ∀ k x, (oracle k x).expect (fun g => ‖g‖^2) ≤ moment
  smooth : ∀ x y, objective y ≤ objective x + inner ℝ (gradient x) (y-x) +
    lipschitz/2 * ‖y-x‖^2

namespace SmoothOracle

noncomputable def run (model : SmoothOracle E) (rate : Nat → ℝ) (n : Nat) (initial : E) :
    Program E := iterate model.oracle (step rate) n initial

noncomputable def value (model : SmoothOracle E) (rate : Nat → ℝ) (initial : E) (n : Nat) : ℝ :=
  (model.run rate n initial).expect model.objective

noncomputable def stationarity (model : SmoothOracle E) (rate : Nat → ℝ) (initial : E)
    (n : Nat) : ℝ := (model.run rate n initial).expect (fun x => ‖model.gradient x‖^2)

theorem one_step (model : SmoothOracle E) (k : Nat) (x : E) (η : ℝ) :
    (model.oracle k x).expect (fun g => model.objective (x - η • g)) ≤
      model.objective x - η*‖model.gradient x‖^2 + model.lipschitz/2*η^2*model.moment := by
  have hs (g : E) : model.objective (x - η • g) ≤
      model.objective x - η*inner ℝ g (model.gradient x) + model.lipschitz/2*η^2*‖g‖^2 := by
    have h := model.smooth x (x - η • g)
    have he : (x - η • g) - x = -η • g := by simp [sub_eq_add_neg, neg_smul]
    rw [he] at h
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at h
    rw [real_inner_comm] at h
    convert h using 1
    ring
  apply (Program.expect_mono _ hs).trans
  rw [Program.expect_add, Program.expect_sub, Program.expect_const, Program.expect_mul,
    Program.expect_mul, Program.expect_inner_right]
  change model.objective x - η*inner ℝ ((model.oracle k x).expect id) (model.gradient x) +
    model.lipschitz/2*η^2*(model.oracle k x).expect (fun g => ‖g‖^2) ≤ _
  rw [model.unbiased, real_inner_self_eq_norm_sq]
  have hL := model.lipschitz_nonneg
  have h := mul_le_mul_of_nonneg_left (model.second_moment k x)
    (show 0 ≤ model.lipschitz/2*η^2 by positivity)
  linarith

theorem value_step (model : SmoothOracle E) (rate : Nat → ℝ) (initial : E) (n : Nat) :
    model.value rate initial (n+1) ≤ model.value rate initial n -
      rate n*model.stationarity rate initial n +
        model.lipschitz/2*(rate n)^2*model.moment := by
  unfold value stationarity run
  simp only [iterate_succ, Program.expect_bind, Program.expect_map, step]
  apply (Program.expect_mono _ (fun x => model.one_step n x (rate n))).trans_eq
  rw [Program.expect_add, Program.expect_sub, Program.expect_const, Program.expect_mul]

theorem weighted_stationarity (model : SmoothOracle E) (rate : Nat → ℝ)
    (initial : E) (N : Nat) :
    (∑ k ∈ Finset.range N, rate k*model.stationarity rate initial k) ≤
      model.objective initial - model.lower +
        model.lipschitz/2*model.moment*∑ k ∈ Finset.range N, (rate k)^2 := by
  have htel : ∀ N, (∑ k ∈ Finset.range N, rate k*model.stationarity rate initial k) ≤
      model.objective initial - model.value rate initial N +
        model.lipschitz/2*model.moment*∑ k ∈ Finset.range N, (rate k)^2 := by
    intro N
    induction N with
    | zero => simp [value, run]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := model.value_step rate initial N
      nlinarith
  have hb : model.lower ≤ model.value rate initial N := by
    unfold value
    simpa only [Program.expect_const] using
      (model.run rate N initial).expect_mono model.bounded_below
  linarith [htel N]

/-- Expected squared gradient at a randomly selected executable iterate.
For `η` proportional to `1/√N`, the bound is `O(1/√N)`. -/
theorem random_iterate_rate (model : SmoothOracle E) (η : ℝ) (hη : 0 < η)
    (initial : E) (N : Nat) (hN : 0 < N) :
    (randomIterate model.oracle (step (fun _ => η)) N hN initial).expect
      (fun x => ‖model.gradient x‖^2) ≤
        (model.objective initial - model.lower) / (η*(N : ℝ)) +
          model.lipschitz*η*model.moment/2 := by
  have h := model.weighted_stationarity (fun _ => η) initial N
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have he : (randomIterate model.oracle (step (fun _ => η)) N hN initial).expect
      (fun x => ‖model.gradient x‖^2) =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, model.stationarity (fun _ => η) initial k := by
    simp only [randomIterate, Program.expect_bind, Program.uniform, Program.expect_draw,
      Program.expect_pure, smul_eq_mul, stationarity, run]
    exact congrArg (fun total : ℝ => (N : ℝ)⁻¹ * total)
      (Fin.sum_univ_eq_sum_range (fun k => (iterate model.oracle
        (step (fun _ => η)) k initial).expect (fun x => ‖model.gradient x‖^2)) N)
  rw [he]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  apply (mul_le_mul_iff_of_pos_right (show (0:ℝ) < η*(N:ℝ) by positivity)).mp
  have heq : ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, model.stationarity (fun _ => η) initial k) *
      (η*(N : ℝ)) = η*∑ k ∈ Finset.range N, model.stationarity (fun _ => η) initial k := by
    field_simp
  rw [heq]
  calc
    _ ≤ model.objective initial - model.lower + model.lipschitz/2*model.moment*((N : ℝ)*η^2) := h
    _ = ((model.objective initial - model.lower) / (η*(N : ℝ)) +
        model.lipschitz*η*model.moment/2) * (η*(N : ℝ)) := by field_simp

end SmoothOracle

end Stochastic.Optimization
