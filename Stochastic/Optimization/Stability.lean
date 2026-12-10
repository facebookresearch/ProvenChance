-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Gaussian
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Stochastic.Optimization.Nonconvex

noncomputable def curvature (x : ℝ) : ℝ := 2*(1-3*x^2)/(1+x^2)^3

theorem gradient_hasDerivAt (x : ℝ) : HasDerivAt gradient (curvature x) x := by
  have hp : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    convert (hasDerivAt_id x).fun_pow 2 using 1 <;> norm_num [id_eq]
  have hbase := (hasDerivAt_const x (1 : ℝ)).add hp
  have hd := hbase.fun_pow 2
  have hn := (hasDerivAt_id x).const_mul 2
  have h := hn.div hd (by positivity : (1+x^2)^2 ≠ 0)
  convert h using 1
  · rfl
  · unfold curvature
    norm_num only [id_eq, Pi.add_apply]
    field_simp
    ring

theorem curvature_abs_le (x : ℝ) : |curvature x| ≤ 2 := by
  have hden : 0 < (1+x^2)^3 := by positivity
  have hp : 0 ≤ x^2 := sq_nonneg x
  have hp2 : 0 ≤ (x^2)^2 := sq_nonneg _
  have hp3 : 0 ≤ (x^2)^3 := pow_nonneg hp 3
  have hnum : |1-3*x^2| ≤ (1+x^2)^3 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  unfold curvature
  rw [abs_div, abs_mul, abs_of_pos hden, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ hden).mpr (by linarith)

theorem gradient_lipschitz (x y : ℝ) : |gradient x-gradient y| ≤ 2*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f' := curvature) (fun x _ => (gradient_hasDerivAt x).hasDerivWithinAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using curvature_abs_le x)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

end Stochastic.Optimization.Nonconvex

namespace Stochastic.Optimization.GaussianOptimization

theorem min_one_lipschitz (a b : ℝ) : |min 1 a-min 1 b| ≤ |a-b| := by
  by_cases ha : a ≤ 1 <;> by_cases hb : b ≤ 1
  · simp only [min_eq_right ha, min_eq_right hb, le_rfl]
  · rw [min_eq_right ha, min_eq_left (le_of_not_ge hb)]
    have ha' : a ≤ b := by linarith
    rw [abs_of_nonpos (by linarith : a-1 ≤ 0), abs_of_nonpos (by linarith : a-b ≤ 0)]
    linarith
  · rw [min_eq_left (le_of_not_ge ha), min_eq_right hb]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-b), abs_of_nonneg (by linarith : 0 ≤ a-b)]
    linarith
  · simp only [min_eq_left (le_of_not_ge ha), min_eq_left (le_of_not_ge hb), sub_self, abs_zero,
      abs_nonneg]

noncomputable def adaptiveRate (η : ℝ) (n : Nat) (initial current : ℝ) : ℝ :=
  η / (((n : ℝ)+1)*(1+min 1 |current-initial|))

theorem adaptiveRate_error (η : ℝ) (hη : 0 ≤ η) (n : Nat) (u v x y : ℝ) :
    |adaptiveRate η n u x-adaptiveRate η n v y| ≤
      η/((n : ℝ)+1)*(|x-y|+|u-v|) := by
  let a := 1+min 1 |x-u|
  let b := 1+min 1 |y-v|
  have ha : 1 ≤ a := by dsimp [a]; linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg (x-u))]
  have hb : 1 ≤ b := by dsimp [b]; linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg (y-v))]
  have hab : 1 ≤ a*b := by nlinarith
  have hdiff : |a-b| ≤ |x-y|+|u-v| := by
    have hm := min_one_lipschitz |x-u| |y-v|
    have ht := abs_abs_sub_abs_le_abs_sub (x-u) (y-v)
    have hs : |(x-u)-(y-v)| ≤ |x-y|+|u-v| := by
      rw [show (x-u)-(y-v) = (x-y)-(u-v) by ring]
      exact abs_sub _ _
    dsimp [a,b]
    simpa only [add_sub_add_left_eq_sub] using hm.trans (ht.trans hs)
  have hid : adaptiveRate η n u x-adaptiveRate η n v y =
      (η/((n : ℝ)+1))*(b-a)/(a*b) := by
    unfold adaptiveRate
    dsimp [a,b]
    field_simp
  rw [hid, abs_div, abs_mul, abs_of_nonneg (div_nonneg hη (by positivity)), abs_sub_comm b a,
    abs_of_nonneg (by linarith : 0 ≤ a*b)]
  have hpos : 0 ≤ η/((n : ℝ)+1) := by positivity
  apply (div_le_self (mul_nonneg hpos (abs_nonneg _)) hab).trans
  exact mul_le_mul_of_nonneg_left hdiff hpos

end Stochastic.Optimization.GaussianOptimization
