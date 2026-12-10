-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryMaximal
public import Stochastic.Statistics.FiniteStitch
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

/-! Integer-only confidence boundaries for every even moment. The complete finite-key law controls one event over all positive prefixes; no conditional-independence premise is needed. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Stochastic.EvenStitch

set_option maxHeartbeats 2000000

def coefficient (m : Nat) : Nat := 2*8^(2*m-1)*2^m*(6*m)^m

theorem coefficient_bound (m : Nat) (hm : 2 ≤ m) :
    PowerMaximal.maximalCoefficient m*(2*(6*(m : ℝ))^m) ≤ (coefficient m : ℝ) := by
  have hc := mul_le_mul_of_nonneg_left (PowerInequalities.coefficient_bound m hm)
    (PowerInequalities.parentCoefficient_nonneg m)
  have h := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*(6*(m : ℝ))^m)
  simpa only [PowerMaximal.maximalCoefficient, PowerInequalities.parentCoefficient,
    coefficient, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm, mul_left_comm,
    mul_assoc] using h

def ceilRoot (m n : Nat) : Nat := Nat.nthRoot (2*m) n+1

theorem ceilRoot_positive (m n : Nat) : 0 < ceilRoot m n := Nat.succ_pos _

theorem ceilRoot_power (m n : Nat) (hm : 0 < m) : n < (ceilRoot m n)^(2*m) :=
  Nat.lt_pow_nthRoot_add_one (by omega) n

def threshold (R : ℚ) (m D epoch : Nat) : ℚ :=
  R*ceilRoot m (coefficient m*(FiniteStitch.horizon epoch)^m*D)

def radius (R : ℚ) (m D n : Nat) : ℚ := threshold R m D n.log2/n

theorem threshold_positive (R : ℚ) (hR : 0 < R) (m D epoch : Nat) :
    0 < threshold R m D epoch := by
  unfold threshold
  exact mul_pos hR (Nat.cast_pos.mpr (ceilRoot_positive _ _))

theorem threshold_power (R : ℚ) (m D epoch : Nat) (hm : 0 < m) :
    (coefficient m : ℝ)*(FiniteStitch.horizon epoch : ℝ)^m*D*(R : ℝ)^(2*m) ≤
      (threshold R m D epoch : ℝ)^(2*m) := by
  let n := coefficient m*(FiniteStitch.horizon epoch)^m*D
  have hn : (n : ℝ) ≤ (ceilRoot m n : ℝ)^(2*m) := by
    exact_mod_cast (ceilRoot_power m n hm).le
  have hR : 0 ≤ (R : ℝ)^(2*m) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have h := mul_le_mul_of_nonneg_left hn hR
  simpa only [threshold, n, Rat.cast_mul, Rat.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h

noncomputable def centeredObservation {W : Nat} (data : Fin BinaryGenerator.cardinal → ℝ)
    (index : Nat) (source : EntropyVector.Words W) : ℝ :=
  if h : index < BinaryGenerator.cardinal then
    data (BinaryGenerator.seededIndex source ⟨index,h⟩) - (BinaryMoments.wordProgram.expect data)
  else 0

noncomputable def path {W : Nat} (data : Fin BinaryGenerator.cardinal → ℝ)
    (source : EntropyVector.Words W) (n : Nat) : ℝ :=
  RademacherMenshov.blockSum (fun i => centeredObservation data i source) 0 n

theorem path_eq {W H n : Nat} (hH : H ≤ BinaryGenerator.cardinal) (hn : n ≤ H)
    (data : Fin BinaryGenerator.cardinal → ℝ) (source : EntropyVector.Words W) :
    BinaryMaximal.path (Fin.castLE hH) (fun _ : Fin H => data) (fun _ => 1) source n = path data source n := by
  unfold BinaryMaximal.path path RademacherMenshov.blockSum
  apply Finset.sum_congr rfl
  intro i hi
  have hiH : i < H := (Finset.mem_range.mp hi).trans_le hn
  have hiQ := hiH.trans_le hH
  simp only [Nat.zero_add, BinaryMaximal.series, dite_eq_left hiH, one_mul,
    centeredObservation, dite_eq_left hiQ, BinaryMoments.observable]
  rfl

theorem variance_eq (H : Nat) (R : ℝ) :
    RademacherMenshov.blockSum (BinaryMaximal.variance (fun _ : Fin H => R) (fun _ => 1)) 0 H =
      (H : ℝ)*R^2 := by
  rw [BinaryMaximal.variance_block _ _ 0 H (by omega)]
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem prefix_bound {W m H : Nat} (hm : 2 ≤ m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (hH : H ≤ BinaryGenerator.cardinal)
    (data : Fin BinaryGenerator.cardinal → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hdata : ∀ i, |data i| ≤ R) (t : ℝ) (ht : 0 < t) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | ∃ n : Nat, n ≤ H ∧ t ≤ |path data source n|} ≤
        (coefficient m : ℝ)*(H : ℝ)^m*R^(2*m)/t^(2*m) := by
  have h := BinaryMaximal.anytime_probability hm hmW hbudget (Fin.castLE hH)
    (Fin.castLE_injective hH) (fun _ : Fin H => data) (fun _ => R) (fun _ => hR)
    (fun _ i => hdata i) (fun _ => 1) t ht
  have hevent : {source : EntropyVector.Words W | ∃ n : Nat, n ≤ H ∧ t ≤
        |BinaryMaximal.path (Fin.castLE hH) (fun _ : Fin H => data) (fun _ => 1) source n -
          BinaryMaximal.path (Fin.castLE hH) (fun _ : Fin H => data) (fun _ => 1) source 0|} =
      {source | ∃ n : Nat, n ≤ H ∧ t ≤ |path data source n|} := by
    ext source
    have hzero : BinaryMaximal.path (Fin.castLE hH) (fun _ : Fin H => data)
        (fun _ => 1) source 0 = 0 := by
      simp only [BinaryMaximal.path, RademacherMenshov.blockSum, Finset.range_zero, Finset.sum_empty]
    constructor <;> rintro ⟨n,hn,hcross⟩ <;> refine ⟨n,hn,?_⟩
    · simpa only [hzero, sub_zero, path_eq hH hn] using hcross
    · simpa only [hzero, sub_zero, path_eq hH hn] using hcross
  rw [hevent, variance_eq] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ (pow_pos ht _).le
  have hc := mul_le_mul_of_nonneg_right (coefficient_bound m hm)
    (by positivity : 0 ≤ ((H : ℝ)*R^2)^m)
  simpa only [mul_pow, ← pow_mul, show 2*m = m*2 by omega, mul_assoc] using hc

theorem epoch_bound {W m : Nat} (hm : 2 ≤ m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (data : Fin BinaryGenerator.cardinal → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (D : Nat) (hD : 0 < D) (epoch : Nat) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | ∃ n : Nat, n ≤ BinaryGenerator.cardinal ∧ n ≤ FiniteStitch.horizon epoch ∧
        (threshold R m D epoch : ℝ) ≤ |path data source n|} ≤ 1/(D : ℝ) := by
  let H := min BinaryGenerator.cardinal (FiniteStitch.horizon epoch)
  have ht : (0 : ℝ) < threshold R m D epoch := Rat.cast_pos.mpr (threshold_positive R hR m D epoch)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hevent : {source : EntropyVector.Words W | ∃ n : Nat,
        n ≤ BinaryGenerator.cardinal ∧ n ≤ FiniteStitch.horizon epoch ∧
          (threshold R m D epoch : ℝ) ≤ |path data source n|} =
      {source | ∃ n : Nat, n ≤ H ∧ (threshold R m D epoch : ℝ) ≤ |path data source n|} := by
    ext source
    simp only [H, le_min_iff, and_assoc]
  rw [hevent]
  apply (prefix_bound hm hmW hbudget (min_le_left _ _) data (R : ℝ)
    (Rat.cast_nonneg.mpr hR.le) hdata _ ht).trans
  apply (div_le_div_iff₀ (pow_pos ht _) hDR).mpr
  have hH : (H : ℝ)^m ≤ (FiniteStitch.horizon epoch : ℝ)^m := by
    exact_mod_cast Nat.pow_le_pow_left (min_le_right BinaryGenerator.cardinal _) m
  have hc : 0 ≤ (coefficient m : ℝ) := Nat.cast_nonneg _
  have hRp : 0 ≤ (R : ℝ)^(2*m) := pow_nonneg (Rat.cast_nonneg.mpr hR.le) _
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hc) hRp) hDR.le
  apply h.trans
  simpa only [one_mul,mul_comm,mul_left_comm,mul_assoc] using threshold_power R m D epoch (by omega)

theorem stitched_bound {W m : Nat} (hm : 2 ≤ m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (data : Fin BinaryGenerator.cardinal → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (J D : Nat) (hD : 0 < D) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | ∃ n : Nat, 0 < n ∧ n ≤ BinaryGenerator.cardinal ∧ n < 2^J ∧
        (threshold R m D n.log2 : ℝ) ≤ |path data source n|} ≤ (J : ℝ)/D := by
  let events (e : Fin J) := {source : EntropyVector.Words W | ∃ n : Nat,
    n ≤ BinaryGenerator.cardinal ∧ n ≤ FiniteStitch.horizon e.val ∧
      (threshold R m D e.val : ℝ) ≤ |path data source n|}
  apply (measureReal_mono (μ := (EntropyVector.seedProgram W).law.toMeasure)
    (show _ ⊆ ⋃ e, events e from ?_)).trans
    (FiniteStitch.simultaneous_bound _ J D events
      (fun e => epoch_bound hm hmW hbudget data R hR hdata D hD e.val))
  rintro source ⟨n,hn,hnQ,hnJ,hbad⟩
  exact Set.mem_iUnion.mpr
    ⟨⟨n.log2,FiniteStitch.epoch_bounded hn hnJ⟩,n,hnQ,FiniteStitch.epoch_horizon n,hbad⟩

end Stochastic.EvenStitch
