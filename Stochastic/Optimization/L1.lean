-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization
public import Init.Data.Vector.OfFn

@[expose] public section

namespace Stochastic.Optimization.L1

open scoped BigOperators

/-- The zero subgradient is chosen at a nondifferentiable coordinate. -/
noncomputable def direction (x : ℝ) : ℝ := if x < 0 then -1 else if x = 0 then 0 else 1

def rationalDirection (x : ℚ) : ℚ := if x < 0 then -1 else if x = 0 then 0 else 1

theorem direction_cast (x : ℚ) : (rationalDirection x : ℝ) = direction x := by
  unfold rationalDirection direction
  split_ifs <;> norm_cast at *

theorem direction_sq_le (x : ℝ) : (direction x)^2 ≤ 1 := by
  unfold direction
  split_ifs <;> norm_num

theorem absolute_subgradient (x u z : ℝ) :
    |x-z| - |u-z| ≤ direction (x-z) * (x-u) := by
  unfold direction
  split_ifs with hn hz
  · rw [abs_of_neg hn]
    nlinarith [neg_le_abs (u-z)]
  · rw [hz, abs_zero]
    simp only [zero_mul]
    simpa only [zero_sub] using neg_nonpos.mpr (abs_nonneg (u-z))
  · rw [abs_of_nonneg (le_of_not_gt hn)]
    nlinarith [le_abs_self (u-z)]

abbrev Vector (d : Nat) := EuclideanSpace ℝ (Fin d)
abbrev RationalVector (d : Nat) := _root_.Vector ℚ d

@[simp] theorem get_ofFn {d : Nat} (f : Fin d → ℚ) (j : Fin d) :
    (_root_.Vector.ofFn f).get j = f j := by
  change (_root_.Vector.ofFn f)[j.val] = _
  exact _root_.Vector.getElem_ofFn j.isLt

noncomputable def embed {d : Nat} (x : RationalVector d) : Vector d :=
  WithLp.toLp 2 (fun j => (x.get j : ℝ))

noncomputable def loss {d : Nat} (z x : Vector d) : ℝ := ∑ j, |x j-z j|

noncomputable def sampleGradient {d : Nat} (z x : Vector d) : Vector d :=
  WithLp.toLp 2 (fun j => direction (x j-z j))

theorem sample_subgradient {d : Nat} (z x u : Vector d) :
    loss z x - loss z u ≤ inner ℝ (sampleGradient z x) (x-u) := by
  unfold loss
  rw [← Finset.sum_sub_distrib, PiLp.inner_apply]
  apply Finset.sum_le_sum
  intro j _
  simpa only [sampleGradient, PiLp.toLp_apply, PiLp.sub_apply, Real.inner_apply] using
    absolute_subgradient (x j) (u j) (z j)

theorem sample_second_moment {d : Nat} (z x : Vector d) : ‖sampleGradient z x‖^2 ≤ (d : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum (fun j _ => direction_sq_le (x j-z j))
    _ = _ := by simp

noncomputable def oracle {d m : Nat} (hm : 0 < m) (data : Fin m → Vector d)
    (_k : Nat) (x : Vector d) : Program (Vector d) :=
  (Program.uniform m hm).map (fun i => sampleGradient (data i) x)

/-- Empirical coordinatewise absolute loss has a globally bounded stochastic
subgradient. The dimension, sample count, and data are arbitrary. -/
noncomputable def model {d m : Nat} (hm : 0 < m) (data : Fin m → Vector d) :
    ConvexOracle (Vector d) where
  objective := fun x => (Program.uniform m hm).expect (fun i => loss (data i) x)
  oracle := oracle hm data
  gradient := fun x => (Program.uniform m hm).expect (fun i => sampleGradient (data i) x)
  moment := d
  moment_nonneg := Nat.cast_nonneg d
  unbiased := by intro k x; simp only [oracle, Program.expect_map, id_eq]
  subgradient := by
    intro x u
    rw [← Program.expect_sub]
    exact ((Program.uniform m hm).expect_mono (fun i => sample_subgradient (data i) x u)).trans_eq
      (Program.expect_inner_right _ _ _)
  second_moment := by
    intro k x
    simp only [oracle, Program.expect_map]
    exact ((Program.uniform m hm).expect_mono (fun i => sample_second_moment (data i) x)).trans_eq
      (Program.expect_const _ _)

def rationalOracle {d m : Nat} (hm : 0 < m) (data : Fin m → RationalVector d)
    (_k : Nat) (x : RationalVector d) : Program (RationalVector d) :=
  (Program.uniform m hm).map (fun i =>
    _root_.Vector.ofFn (fun j => rationalDirection (x.get j-(data i).get j)))

def rationalStep {d : Nat} (rate : Nat → ℚ) (k : Nat) (x g : RationalVector d) :
    RationalVector d :=
  _root_.Vector.ofFn (fun j : Fin d => x.get j-rate k*g.get j)

@[simp] theorem rationalStep_apply {d : Nat} (rate : Nat → ℚ) (k : Nat)
    (x g : RationalVector d) (j : Fin d) :
    (rationalStep rate k x g).get j = x.get j-rate k*g.get j := get_ofFn _ _

def run {d m : Nat} (hm : 0 < m) (data : Fin m → RationalVector d)
    (rate : Nat → ℚ) (n : Nat) (initial : RationalVector d) : Program (RationalVector d) :=
  iterate (rationalOracle hm data) (rationalStep rate) n initial

theorem oracle_map {d m : Nat} (hm : 0 < m) (data : Fin m → RationalVector d)
    (k : Nat) (x : RationalVector d) :
    (rationalOracle hm data k x).map embed = oracle hm (fun i => embed (data i)) k (embed x) := by
  simp only [rationalOracle, oracle, Program.map_comp]
  congr 1
  funext i
  ext j
  simp only [Function.comp_def, embed, sampleGradient, PiLp.toLp_apply, get_ofFn, Rat.cast_sub,
    direction_cast]

theorem step_map {d : Nat} (rate : Nat → ℚ) (k : Nat) (x g : RationalVector d) :
    embed (rationalStep rate k x g) = step (fun k => (rate k : ℝ)) k (embed x) (embed g) := by
  ext j
  simp only [embed, rationalStep_apply, step, PiLp.toLp_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, Rat.cast_sub, Rat.cast_mul]

/-- This identity connects the executable rational update to the analyzed
vector algorithm, including its adaptive oracle at every state. -/
theorem run_map {d m : Nat} (hm : 0 < m) (data : Fin m → RationalVector d)
    (rate : Nat → ℚ) (n : Nat) (initial : RationalVector d) :
    (run hm data rate n initial).map embed =
      (model hm (fun i => embed (data i))).run (fun k => (rate k : ℝ)) n (embed initial) :=
  iterate_map (rationalOracle hm data) (rationalStep rate)
    (oracle hm (fun i => embed (data i))) (step (fun k => (rate k : ℝ))) embed embed
    (oracle_map hm data) (step_map rate) n initial

theorem executable_risk {d m : Nat} (hm : 0 < m) (data : Fin m → RationalVector d)
    (η : ℚ) (hη : 0 < η) (N : Nat) (hN : 0 < N) (initial : RationalVector d) (u : Vector d) :
    (randomIterate (rationalOracle hm data) (rationalStep (fun _ => η)) N hN initial).expect
      (fun q => (model hm (fun i => embed (data i))).objective (embed q) -
        (model hm (fun i => embed (data i))).objective u) ≤
      ‖embed initial-u‖^2/(2*(η : ℝ)*N) + (η : ℝ)*d/2 := by
  have hmap := randomIterate_map (rationalOracle hm data) (rationalStep (fun _ => η))
    (oracle hm (fun i => embed (data i))) (step (fun _ => (η : ℝ))) embed embed
    (oracle_map hm data) (step_map (fun _ => η)) N hN initial
  have h := (model hm (fun i => embed (data i))).random_iterate_rate (η : ℝ)
    (by exact_mod_cast hη) (embed initial) u N hN
  change (randomIterate (oracle hm (fun i => embed (data i)))
    (step (fun _ => (η : ℝ))) N hN (embed initial)).expect _ ≤ _ at h
  rw [← hmap, Program.expect_map] at h
  exact h

end Stochastic.Optimization.L1
