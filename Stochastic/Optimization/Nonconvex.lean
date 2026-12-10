-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Smooth
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace Stochastic.Optimization.Nonconvex

open scoped BigOperators

/-- A smooth, bounded, genuinely nonconvex objective with rational arithmetic. -/
noncomputable def objective (x : ℝ) : ℝ := x^2/(1+x^2)
noncomputable def gradient (x : ℝ) : ℝ := 2*x/(1+x^2)^2

def rationalGradient (x : ℚ) : ℚ := 2*x/(1+x^2)^2

theorem gradient_cast (x : ℚ) : (rationalGradient x : ℝ) = gradient x := by
  simp only [rationalGradient, gradient, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]

theorem objective_hasDerivAt (x : ℝ) : HasDerivAt objective (gradient x) x := by
  have hp : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    convert (hasDerivAt_id x).fun_pow 2 using 1 <;> norm_num [id_eq]
  have hd : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add hp using 1
    simp
  have h := hp.div hd (by positivity : 1+x^2 ≠ 0)
  convert h using 1
  · rfl
  · unfold gradient
    congr 1
    ring

theorem objective_nonneg (x : ℝ) : 0 ≤ objective x := by unfold objective; positivity

theorem gradient_sq_le (x : ℝ) : (gradient x)^2 ≤ 1 := by
  unfold gradient
  rw [div_pow]
  apply (div_le_one (show 0 < ((1+x^2)^2)^2 by positivity)).mpr
  nlinarith only [sq_nonneg x, sq_nonneg (x^2), pow_nonneg (sq_nonneg x) 3,
    pow_nonneg (sq_nonneg x) 4]

theorem smooth_descent (x y : ℝ) :
    objective y ≤ objective x + gradient x*(y-x) + (y-x)^2 := by
  have hden : 0 < (1+x^2)^2*(1+y^2) := by positivity
  have hn : 1-x^2-2*x*y ≤ (1+x^2)^2*(1+y^2) := by
    have hid : (1+x^2)^2*(1+y^2) - (1-x^2-2*x*y) =
        (x+y)^2 + (2*x^2+x^4)*(1+y^2) := by ring
    have hp : 0 ≤ (x+y)^2 + (2*x^2+x^4)*(1+y^2) := by positivity
    linarith
  have hratio := (div_le_one hden).mpr hn
  have he : objective y - objective x - gradient x*(y-x) =
      (y-x)^2*((1-x^2-2*x*y)/((1+x^2)^2*(1+y^2))) := by
    unfold objective gradient
    field_simp
    ring
  have hb := mul_le_mul_of_nonneg_left hratio (sq_nonneg (y-x))
  rw [← he] at hb
  linarith

theorem not_convex : ¬ ConvexOn ℝ Set.univ objective := by
  rintro ⟨_, h⟩
  have hc := h (x := 0) (Set.mem_univ 0) (y := 2) (Set.mem_univ 2)
    (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  norm_num [objective, smul_eq_mul] at hc

noncomputable def oracle (_k : Nat) (x : ℝ) : Program ℝ :=
  (Program.uniform 2 (by decide)).map (fun i => if i.val = 0 then 0 else 2*gradient x)

/-- The gradient is randomly dropped or doubled. It is unbiased with a
uniformly bounded second moment, so this is an actual stochastic oracle. -/
noncomputable def model : SmoothOracle ℝ where
  objective := objective
  gradient := gradient
  gradient_correct := by
    intro x
    apply hasFDerivAt_iff_hasDerivAt.mpr
    simpa only [innerSL_apply_apply, Real.inner_apply, mul_one] using objective_hasDerivAt x
  oracle := oracle
  lipschitz := 2
  lipschitz_nonneg := by norm_num
  lower := 0
  bounded_below := objective_nonneg
  moment := 2
  moment_nonneg := by norm_num
  unbiased := by
    intro k x
    simp only [oracle, Program.expect_map, Program.expect_uniform, Fin.sum_univ_two, id_eq,
      smul_eq_mul]
    norm_num
    ring
  second_moment := by
    intro k x
    simp only [oracle, Program.expect_map, Program.expect_uniform, Fin.sum_univ_two, smul_eq_mul]
    norm_num
    nlinarith [gradient_sq_le x, sq_abs (gradient x)]
  smooth := by
    intro x y
    simpa only [Real.inner_apply, Real.norm_eq_abs, sq_abs, div_self (by norm_num : (2:ℝ) ≠ 0),
      one_mul] using smooth_descent x y

def rationalOracle (_k : Nat) (x : ℚ) : Program ℚ :=
  (Program.uniform 2 (by decide)).map (fun i => if i.val = 0 then 0 else 2*rationalGradient x)

def rationalStep (rate : Nat → ℚ) (k : Nat) (x g : ℚ) : ℚ := x-rate k*g

def run (rate : Nat → ℚ) (n : Nat) (initial : ℚ) : Program ℚ :=
  iterate rationalOracle (rationalStep rate) n initial

theorem oracle_map (k : Nat) (x : ℚ) :
    (rationalOracle k x).map (fun q : ℚ => (q : ℝ)) = oracle k (x : ℝ) := by
  simp only [rationalOracle, oracle, Program.map_comp]
  congr 1
  funext i
  simp only [Function.comp_def, apply_ite, Rat.cast_zero, Rat.cast_mul, Rat.cast_ofNat,
    gradient_cast]
  split_ifs <;> rfl

theorem step_map (rate : Nat → ℚ) (k : Nat) (x g : ℚ) :
    (rationalStep rate k x g : ℝ) = step (fun k => (rate k : ℝ)) k (x : ℝ) (g : ℝ) := by
  simp only [rationalStep, step, smul_eq_mul, Rat.cast_sub, Rat.cast_mul]

theorem run_map (rate : Nat → ℚ) (n : Nat) (initial : ℚ) :
    (run rate n initial).map (fun q : ℚ => (q : ℝ)) =
      model.run (fun k => (rate k : ℝ)) n (initial : ℝ) :=
  iterate_map rationalOracle (rationalStep rate) oracle (step (fun k => (rate k : ℝ)))
    (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ)) oracle_map (step_map rate) n initial

theorem executable_stationarity (η : ℚ) (hη : 0 < η) (N : Nat) (hN : 0 < N) (initial : ℚ) :
    (randomIterate rationalOracle (rationalStep (fun _ => η)) N hN initial).expect
      (fun q => (gradient (q : ℝ))^2) ≤
        objective (initial : ℝ)/((η : ℝ)*N) + 2*(η : ℝ) := by
  have hmap := randomIterate_map rationalOracle (rationalStep (fun _ => η)) oracle
    (step (fun _ => (η : ℝ))) (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ)) oracle_map
    (step_map (fun _ => η)) N hN initial
  have h := model.random_iterate_rate (η : ℝ) (by exact_mod_cast hη) (initial : ℝ) N hN
  dsimp only [model] at h
  rw [← hmap, Program.expect_map] at h
  simp only [Real.norm_eq_abs, sq_abs, sub_zero] at h
  nlinarith [h]

end Stochastic.Optimization.Nonconvex
