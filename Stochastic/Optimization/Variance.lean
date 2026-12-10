-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Smooth
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Smooth finite oracles with bounded noise variance

Unlike a global gradient second-moment bound, this contract permits unbounded
gradients. Unbiasedness and a second moment relative to the gradient describe
bounded centered noise. The variable-step bound applies to the same finite
adaptive `iterate` program; finite support supplies finite-horizon integrability.
The descent inequality is the classical smooth stochastic-gradient estimate.
-/

namespace Stochastic.Optimization

open scoped BigOperators

structure SmoothVarianceOracle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  objective : E → ℝ
  gradient : E → E
  gradient_correct : ∀ x, HasFDerivAt objective (innerSL ℝ (gradient x)) x
  oracle : Nat → E → Program E
  lipschitz : ℝ
  lipschitz_nonneg : 0 ≤ lipschitz
  lower : ℝ
  bounded_below : ∀ x, lower ≤ objective x
  variance : ℝ
  variance_nonneg : 0 ≤ variance
  unbiased : ∀ k x, (oracle k x).expect id = gradient x
  second_moment : ∀ k x, (oracle k x).expect (fun g => ‖g‖ ^ 2) ≤ ‖gradient x‖ ^ 2 + variance
  smooth : ∀ x y, objective y ≤ objective x + inner ℝ (gradient x) (y - x) +
    lipschitz / 2 * ‖y - x‖ ^ 2

namespace SmoothVarianceOracle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def run (model : SmoothVarianceOracle E) (rate : Nat → ℝ) (n : Nat) (initial : E) :
    Program E := iterate model.oracle (step rate) n initial

noncomputable def value (model : SmoothVarianceOracle E) (rate : Nat → ℝ) (initial : E) (n : Nat) :
    ℝ := (model.run rate n initial).expect model.objective

noncomputable def stationarity (model : SmoothVarianceOracle E) (rate : Nat → ℝ)
    (initial : E) (n : Nat) : ℝ := (model.run rate n initial).expect (fun x => ‖model.gradient x‖ ^ 2)

theorem one_step (model : SmoothVarianceOracle E) (k : Nat) (x : E) (η : ℝ)
    (hη : 0 ≤ η) (hstep : model.lipschitz * η ≤ 1) :
    (model.oracle k x).expect (fun g => model.objective (x - η • g)) ≤
      model.objective x - η / 2 * ‖model.gradient x‖ ^ 2 +
        model.lipschitz / 2 * η ^ 2 * model.variance := by
  have hs (g : E) : model.objective (x - η • g) ≤
      model.objective x - η * inner ℝ g (model.gradient x) +
        model.lipschitz / 2 * η ^ 2 * ‖g‖ ^ 2 := by
    have h := model.smooth x (x - η • g)
    have he : (x - η • g) - x = -η • g := by simp [sub_eq_add_neg, neg_smul]
    rw [he] at h
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at h
    rw [real_inner_comm] at h
    convert h using 1; ring
  have h := Program.expect_mono (model.oracle k x) hs
  rw [Program.expect_add, Program.expect_sub, Program.expect_const, Program.expect_mul,
    Program.expect_mul, Program.expect_inner_right] at h
  change (model.oracle k x).expect (fun g => model.objective (x - η • g)) ≤
    model.objective x - η * inner ℝ ((model.oracle k x).expect id) (model.gradient x) +
      model.lipschitz / 2 * η ^ 2 * (model.oracle k x).expect (fun g => ‖g‖ ^ 2) at h
  rw [model.unbiased, real_inner_self_eq_norm_sq] at h
  have hL := model.lipschitz_nonneg
  have hm := mul_le_mul_of_nonneg_left (model.second_moment k x)
    (show 0 ≤ model.lipschitz / 2 * η ^ 2 by positivity)
  have hr := mul_le_mul_of_nonneg_right hstep hη
  have hg := sq_nonneg ‖model.gradient x‖
  have hd := mul_le_mul_of_nonneg_right hr hg
  nlinarith

theorem value_step (model : SmoothVarianceOracle E) (rate : Nat → ℝ) (initial : E) (n : Nat)
    (hη : 0 ≤ rate n) (hstep : model.lipschitz * rate n ≤ 1) :
    model.value rate initial (n + 1) ≤ model.value rate initial n -
      rate n / 2 * model.stationarity rate initial n +
        model.lipschitz / 2 * (rate n) ^ 2 * model.variance := by
  unfold value stationarity run
  simp only [iterate_succ, Program.expect_bind, Program.expect_map, step]
  apply (Program.expect_mono _ (fun x => model.one_step n x (rate n) hη hstep)).trans_eq
  rw [Program.expect_add, Program.expect_sub, Program.expect_const, Program.expect_mul]

/-- A variable schedule is weighted by its actual step sizes. No claim about
a uniformly chosen iterate under a variable schedule is made by this theorem. -/
theorem weighted_stationarity (model : SmoothVarianceOracle E) (rate : Nat → ℝ)
    (initial : E) (N : Nat) (hη : ∀ k < N, 0 ≤ rate k)
    (hstep : ∀ k < N, model.lipschitz * rate k ≤ 1) :
    (∑ k ∈ Finset.range N, rate k * model.stationarity rate initial k) ≤
      2 * (model.objective initial - model.lower) +
        model.lipschitz * model.variance * ∑ k ∈ Finset.range N, (rate k) ^ 2 := by
  have htel : ∀ n ≤ N, (∑ k ∈ Finset.range n, rate k * model.stationarity rate initial k) ≤
      2 * (model.objective initial - model.value rate initial n) +
        model.lipschitz * model.variance * ∑ k ∈ Finset.range n, (rate k) ^ 2 := by
    intro n
    induction n with
    | zero => intro _; simp [value, run]
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hv := model.value_step rate initial n (hη n (by omega)) (hstep n (by omega))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith
  have hb : model.lower ≤ model.value rate initial N := by
    unfold value
    simpa only [Program.expect_const] using
      (model.run rate N initial).expect_mono model.bounded_below
  linarith [htel N le_rfl]

end SmoothVarianceOracle

namespace QuadraticVariance

noncomputable def objective (x : ℝ) : ℝ := x ^ 2 / 2

noncomputable def oracle (amplitude x : ℝ) : Program ℝ :=
  (Program.uniform 2 (by decide)).map (fun i => x + if i.val = 0 then amplitude else -amplitude)

/-- A quadratic objective with arbitrarily large gradients and centered
two-point noise instantiates the variance contract. -/
noncomputable def model (amplitude : ℝ) : SmoothVarianceOracle ℝ where
  objective := objective
  gradient := id
  gradient_correct x := by
    have h : HasDerivAt objective x x := by
      convert ((hasDerivAt_id x).fun_pow 2).div_const 2 using 1
      · funext y
        dsimp [objective]
      · norm_num
    apply hasFDerivAt_iff_hasDerivAt.mpr
    simpa only [innerSL_apply_apply, Real.inner_apply, mul_one, id_eq] using h
  oracle := fun _ x => oracle amplitude x
  lipschitz := 1
  lipschitz_nonneg := by norm_num
  lower := 0
  bounded_below x := div_nonneg (sq_nonneg x) (by norm_num)
  variance := amplitude ^ 2
  variance_nonneg := sq_nonneg _
  unbiased _ x := by
    simp [oracle, Program.expect_map, Program.expect_uniform, Fin.sum_univ_two, smul_eq_mul]
    ring
  second_moment _ x := by
    simp [oracle, Program.expect_map, Program.expect_uniform, Fin.sum_univ_two,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith
  smooth x y := by
    simp only [objective, id_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith

end QuadraticVariance
end Stochastic.Optimization
