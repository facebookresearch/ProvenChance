-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRGeneralVariance

@[expose] public section

/-! Sharper linear-error probabilities for the actual k-wise SR family.
The fourth-moment result applies when four-word joint laws are available;
the Cantelli result uses only the two-word laws. -/

namespace Stochastic.SRGeneralInput

open Numeric.SRBlock

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable def directedCentered {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (source : EntropyVector.Words n) : ℝ :=
  (B : ℝ)/2-(biasSign k : ℝ)*roundingError bound source

theorem directedCentered_eq {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (source : EntropyVector.Words n) :
    directedCentered bound source =
      -(biasSign k : ℝ)*(roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2) := by
  unfold directedCentered
  calc
    _ = -(biasSign k : ℝ)*roundingError bound source+(biasSign k : ℝ)^2*(B : ℝ)/2 := by
      rw [biasSign_sq]
      ring
    _ = _ := by ring

theorem directedCentered_mean {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) :
    (EntropyVector.seedProgram n).expect (directedCentered bound) = 0 := by
  unfold directedCentered
  rw [Program.expect_sub,Program.expect_const,directed_error_mean bound hk]
  ring

theorem directedCentered_second {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 2 ≤ k) :
    (EntropyVector.seedProgram n).expect (fun source => directedCentered bound source^2) =
      (B : ℝ)*((k : ℝ)+1)/4 := by
  have hf : (fun source => directedCentered bound source^2) =
      fun source => (roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2)^2 := by
    funext source
    rw [directedCentered_eq,mul_pow,neg_sq,biasSign_sq,one_mul]
  rw [hf,centered_second_moment bound hk]

theorem directedCentered_fourth {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 4 ≤ k) :
    (EntropyVector.seedProgram n).expect (fun source => directedCentered bound source^4) =
      (3*((B : ℝ)*((k : ℝ)+1))^2-2*(B : ℝ)*((k : ℝ)+1))/16 := by
  have hs : (-(biasSign k : ℝ))^4 = 1 := by
    calc
      _ = ((biasSign k : ℝ)^2)^2 := by ring
      _ = _ := by rw [biasSign_sq]; norm_num
  have hf : (fun source => directedCentered bound source^4) =
      fun source => (roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2)^4 := by
    funext source
    rw [directedCentered_eq,mul_pow,hs,one_mul]
  rw [hf,centered_fourth_moment bound hk]

theorem directedCentered_lowerTail {B k n : Nat} (bound : B*(k+1) ≤ n*2) :
    FiniteCantelli.lowerTail (directedCentered bound) ((B : ℝ)/4) = linearLoss bound := by
  funext source
  have hiff : directedCentered bound source ≤ (B : ℝ)/4 ↔
      (B : ℝ)/4 ≤ (biasSign k : ℝ)*roundingError bound source := by
    unfold directedCentered
    constructor <;> intro h <;> linarith
  simp only [FiniteCantelli.lowerTail,linearLoss,hiff]

theorem linear_error_probability_cantelli {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (hk : 2 ≤ k) (hB : 0 < B) :
    (B : ℝ)/((B : ℝ)+4*((k : ℝ)+1)) ≤ (EntropyVector.seedProgram n).law.toMeasure.real
      {source | (B : ℝ)/4 ≤ (biasSign k : ℝ)*roundingError bound source} := by
  have hp : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have h := FiniteCantelli.lower_tail (EntropyVector.seedProgram n) (directedCentered bound)
    ((B : ℝ)/4) ((B : ℝ)*((k : ℝ)+1)/4) (by positivity) (by positivity)
    (directedCentered_mean bound (by omega)) (directedCentered_second bound hk)
  have hid : ((B : ℝ)/4)^2/((B : ℝ)*((k : ℝ)+1)/4+((B : ℝ)/4)^2) =
      (B : ℝ)/((B : ℝ)+4*((k : ℝ)+1)) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  rw [hid,directedCentered_lowerTail,linearLoss_probability] at h
  exact h

theorem linear_error_probability_fourth {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (hk : 4 ≤ k) (hB : 0 < B) :
    1-(3*((B : ℝ)*((k : ℝ)+1))^2-2*(B : ℝ)*((k : ℝ)+1))/(16*((B : ℝ)/4)^4) ≤
      (EntropyVector.seedProgram n).law.toMeasure.real
        {source | (B : ℝ)/4 ≤ (biasSign k : ℝ)*roundingError bound source} := by
  have hp : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have h := FiniteCantelli.lower_tail_fourth (EntropyVector.seedProgram n) (directedCentered bound)
    ((B : ℝ)/4) ((3*((B : ℝ)*((k : ℝ)+1))^2-2*(B : ℝ)*((k : ℝ)+1))/16)
    (by positivity) (directedCentered_fourth bound hk)
  rw [directedCentered_lowerTail,linearLoss_probability] at h
  simpa only [div_div] using h

end Stochastic.SRGeneralInput
