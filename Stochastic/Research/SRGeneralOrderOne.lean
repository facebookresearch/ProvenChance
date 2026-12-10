-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRGeneralProbability
public import Stochastic.Randomness.CompletionBaseBits

@[expose] public section

/-! The order-one case has two equal active word signs in every block.
Its centered error is a sum of independent input signs, with variance B
rather than the B*(k+1)/4 formula valid for k ≥ 2. -/

namespace Stochastic.SRGeneralInput

open Numeric.SRBlock
open scoped BigOperators

set_option maxHeartbeats 2000000

theorem code_one_xor (values : Fin 2 → Fin BinaryGenerator.cardinal) :
    NativeCompletion.code values 1 = values 0 := by
  change NativeCompletion.xorSum (fun i : Fin 1 => values i.castSucc) = values 0
  apply BinaryGenerator.fieldEncoding.injective
  rw [NativeCompletion.xorSum_encoding]
  simp only [Fin.sum_univ_one,Fin.castSucc_zero]

def oneSites {B : Nat} (block : Fin B) : Fin (B*(1+1)) :=
  finProdFinEquiv (block,(0 : Fin 2))

theorem oneSites_injective {B : Nat} : Function.Injective (oneSites (B := B)) := by
  intro i j h
  exact congrArg Prod.fst (finProdFinEquiv.injective h)

theorem one_sign_zero {B n : Nat} (bound : B*(1+1) ≤ n*2)
    (source : EntropyVector.Words n) (block : Fin B) :
    CompletionSignFamily.sign bound (block,0) source =
      Rademacher.sign (CompletionBaseBits.bits bound oneSites source block) := rfl

theorem one_sign_xor {B n : Nat} (bound : B*(1+1) ≤ n*2)
    (source : EntropyVector.Words n) (block : Fin B) :
    CompletionSignFamily.sign bound (block,1) source =
      Rademacher.sign (CompletionBaseBits.bits bound oneSites source block) := by
  change Rademacher.sign (RademacherFamily.select (NativeCompletion.code
    (CompletionLaw.reshape B 1 BinaryGenerator.cardinal (NativeCompletion.coefficients bound source) block) 1)) =
      Rademacher.sign (RademacherFamily.select
        (CompletionLaw.reshape B 1 BinaryGenerator.cardinal (NativeCompletion.coefficients bound source) block 0))
  rw [code_one_xor]

theorem one_centered_linear {B n : Nat} (bound : B*(1+1) ≤ n*2)
    (source : EntropyVector.Words n) :
    roundingError bound source-(B : ℝ)/2 =
      ∑ block : Fin B, (-1 : ℝ)*Rademacher.sign (CompletionBaseBits.bits bound oneSites source block) := by
  have hs : (biasSign 1 : ℝ) = 1 := by norm_num [biasSign]
  calc
    _ = ∑ block : Fin B, (2*(units 1 (countUp (entropy bound source block)) : ℝ)-1) := by
      simp only [roundingError,totalUnits,Nat.cast_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_one]
      ring
    _ = _ := Finset.sum_congr rfl (fun block _ => by
      have h := block_centered_linear bound source block
      rw [hs] at h
      simp only [Nat.cast_one] at h
      change 2*(units 1 (countUp (entropy bound source block)) : ℝ)-(1+1)/2 =
        -(1/2 : ℝ)*(∑ i : Fin 2, CompletionSignFamily.sign bound
          (block,Fin.castLE (by decide : 2 ≤ 3) i) source) at h
      rw [Fin.sum_univ_two] at h
      have hc0 : Fin.castLE (by decide : 2 ≤ 3) (0 : Fin 2) = (0 : Fin 3) := rfl
      have hc1 : Fin.castLE (by decide : 2 ≤ 3) (1 : Fin 2) = (1 : Fin 3) := rfl
      rw [hc0,hc1,one_sign_zero,one_sign_xor] at h
      linarith)

theorem one_centered_second_moment {B n : Nat} (bound : B*(1+1) ≤ n*2) :
    (EntropyVector.seedProgram n).expect
      (fun source => (roundingError bound source-(B : ℝ)/2)^2) = (B : ℝ) := by
  have hf : (fun source => (roundingError bound source-(B : ℝ)/2)^2) =
      fun source => (∑ block : Fin B,
        (-1 : ℝ)*Rademacher.sign (CompletionBaseBits.bits bound oneSites source block))^2 := by
    funext source
    rw [one_centered_linear]
  rw [hf,CompletionBaseBits.weighted_moment bound oneSites oneSites_injective _ 2,Rademacher.second_moment]
  simp only [neg_one_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem one_centered_fourth_moment {B n : Nat} (bound : B*(1+1) ≤ n*2) :
    (EntropyVector.seedProgram n).expect
      (fun source => (roundingError bound source-(B : ℝ)/2)^4) = 3*(B : ℝ)^2-2*(B : ℝ) := by
  have hf : (fun source => (roundingError bound source-(B : ℝ)/2)^4) =
      fun source => (∑ block : Fin B,
        (-1 : ℝ)*Rademacher.sign (CompletionBaseBits.bits bound oneSites source block))^4 := by
    funext source
    rw [one_centered_linear]
  rw [hf,CompletionBaseBits.weighted_moment bound oneSites oneSites_injective _ 4,Rademacher.fourth_moment]
  norm_num only [neg_one_sq,show (-1 : ℝ)^4 = 1 by norm_num,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem one_error_second_moment {B n : Nat} (bound : B*(1+1) ≤ n*2) :
    (EntropyVector.seedProgram n).expect (fun source => roundingError bound source^2) =
      (B : ℝ)^2/4+(B : ℝ) := by
  have hmean : (EntropyVector.seedProgram n).expect (roundingError bound) = (B : ℝ)/2 := by
    simpa only [show (biasSign 1 : ℝ) = 1 by norm_num [biasSign],one_mul] using
      roundingError_mean bound (by decide)
  have hf : (fun source => (roundingError bound source-(B : ℝ)/2)^2) =
      fun source => (roundingError bound source^2-(B : ℝ)*roundingError bound source)+(B : ℝ)^2/4 := by
    funext source
    ring
  have h := one_centered_second_moment bound
  rw [hf,Program.expect_add,Program.expect_sub,Program.expect_mul,hmean,Program.expect_const] at h
  linarith

theorem one_linear_error_probability_cantelli {B n : Nat} (bound : B*(1+1) ≤ n*2) (hB : 0 < B) :
    (B : ℝ)/((B : ℝ)+16) ≤ (EntropyVector.seedProgram n).law.toMeasure.real
      {source | (B : ℝ)/4 ≤ (biasSign 1 : ℝ)*roundingError bound source} := by
  have hp : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hsecond : (EntropyVector.seedProgram n).expect
      (fun source => directedCentered bound source^2) = (B : ℝ) := by
    have hs : (biasSign 1 : ℝ) = 1 := by norm_num [biasSign]
    have hf : (fun source => directedCentered bound source^2) =
        fun source => (roundingError bound source-(B : ℝ)/2)^2 := by
      funext source
      rw [directedCentered_eq,hs,one_mul,neg_one_mul,neg_sq]
    rw [hf,one_centered_second_moment]
  have h := FiniteCantelli.lower_tail (EntropyVector.seedProgram n) (directedCentered bound)
    ((B : ℝ)/4) (B : ℝ) (by positivity) (by positivity)
    (directedCentered_mean bound (by decide)) hsecond
  have hid : ((B : ℝ)/4)^2/((B : ℝ)+((B : ℝ)/4)^2) = (B : ℝ)/((B : ℝ)+16) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  rw [hid,directedCentered_lowerTail,linearLoss_probability] at h
  exact h

theorem one_linear_error_probability_fourth {B n : Nat} (bound : B*(1+1) ≤ n*2) (hB : 0 < B) :
    1-(3*(B : ℝ)^2-2*(B : ℝ))/((B : ℝ)/4)^4 ≤
      (EntropyVector.seedProgram n).law.toMeasure.real
        {source | (B : ℝ)/4 ≤ (biasSign 1 : ℝ)*roundingError bound source} := by
  have hp : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hs : (biasSign 1 : ℝ) = 1 := by norm_num [biasSign]
  have hf : (fun source => directedCentered bound source^4) =
      fun source => (roundingError bound source-(B : ℝ)/2)^4 := by
    funext source
    unfold directedCentered
    rw [hs,one_mul]
    ring
  have hfourth : (EntropyVector.seedProgram n).expect
      (fun source => directedCentered bound source^4) = 3*(B : ℝ)^2-2*(B : ℝ) := by
    rw [hf,one_centered_fourth_moment]
  have h := FiniteCantelli.lower_tail_fourth (EntropyVector.seedProgram n) (directedCentered bound)
    ((B : ℝ)/4) (3*(B : ℝ)^2-2*(B : ℝ)) (by positivity) hfourth
  rwa [directedCentered_lowerTail,linearLoss_probability] at h

end Stochastic.SRGeneralInput
