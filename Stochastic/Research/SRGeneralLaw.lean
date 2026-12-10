-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRGeneralInput
public import Stochastic.Research.SRFixedLaw
public import Stochastic.Statistics.CoinCount

@[expose] public section

/-! Exact finite-source expectations for the executed k-wise SR family.
Its mean error is `-B/2` for even k and `B/2` for odd k. The complete word
law, including sites from different blocks, is `NativeCompletion.seeded_tuple_law`.
No independence of adaptive rounding errors is assumed. -/

namespace Stochastic.SRGeneralInput

open Numeric.SRIEEE Numeric.SRBlock
open MeasureTheory
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def prefixSites {B k : Nat} (block : Fin B) (i : Fin k) : Fin B × Fin (k+2) :=
  (block,⟨i.val,by omega⟩)

theorem prefixSites_injective {B k : Nat} (block : Fin B) :
    Function.Injective (prefixSites (k := k) block) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun site : Fin B × Fin (k+2) => site.2.val) h

def blockBits {B k n : Nat} (bound : B*(k+1) ≤ n*2) (block : Fin B)
    (source : EntropyVector.Words n) : Fin k → Bool :=
  fun i => RademacherFamily.select (NativeCompletion.tuple bound (prefixSites block) source i)

theorem blockBits_law {B k n : Nat} (bound : B*(k+1) ≤ n*2) (block : Fin B) :
    (EntropyVector.seedProgram n).law.map (blockBits bound block) = (Program.iid k Program.coin).law := by
  have h := congrArg (fun law : PMF (Fin k → Fin BinaryGenerator.cardinal) =>
      law.map (fun values i => RademacherFamily.select (values i)))
    (NativeCompletion.seeded_tuple_law bound (prefixSites block) le_rfl (prefixSites_injective block))
  have hs :
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive k).law.map
        (fun values i => RademacherFamily.select (values i)) = (Program.iid k Program.coin).law := by
    rw [FinitePolynomial.seedProgram,← Program.law_map,Program.iid_map]
    ext bits
    simp only [Program.law_iid_apply,Program.law_map,RademacherFamily.select_uniform]
  unfold blockBits
  simpa only [PMF.map_comp,Function.comp_def] using h.trans hs

theorem countUp_as_bits {B k n : Nat} (bound : B*(k+1) ≤ n*2) (block : Fin B)
    (source : EntropyVector.Words n) :
    countUp (entropy bound source block) = CoinCount.count (blockBits bound block source) := by
  rw [countUp_eq_sum]
  unfold CoinCount.count
  apply Finset.sum_congr rfl
  intro i _
  have hp : prefixEntropy (entropy bound source block) i =
      (BitVec.ofFin (NativeCompletion.tuple bound (prefixSites block) source i)).toNat := rfl
  rw [hp,SRFixedInput.up_bit]
  rfl

theorem countUp_expect {B k n : Nat} (bound : B*(k+1) ≤ n*2) (block : Fin B) :
    (EntropyVector.seedProgram n).expect
      (fun source => (countUp (entropy bound source block) : ℝ)) = (k : ℝ)/2 := by
  have he : (EntropyVector.seedProgram n).expect
      (fun source => (CoinCount.count (blockBits bound block source) : ℝ)) =
      (Program.iid k Program.coin).expect (fun bits => (CoinCount.count bits : ℝ)) := by
    rw [← Program.expect_map (EntropyVector.seedProgram n) (blockBits bound block)
        (fun bits : Fin k → Bool => (CoinCount.count bits : ℝ)),
      Program.expect_eq_integral,Program.expect_eq_integral,Program.law_map,blockBits_law]
  have hf := funext (fun source => congrArg (fun value : Nat => (value : ℝ))
    (countUp_as_bits bound block source))
  rw [hf,he,CoinCount.expect_count]

theorem countParity_expect {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) (block : Fin B) :
    (EntropyVector.seedProgram n).expect
      (fun source => ((countUp (entropy bound source block)%2 : Nat) : ℝ)) = (1/2 : ℝ) := by
  have he : (EntropyVector.seedProgram n).expect
      (fun source => ((CoinCount.count (blockBits bound block source)%2 : Nat) : ℝ)) =
      (Program.iid k Program.coin).expect (fun bits => ((CoinCount.count bits%2 : Nat) : ℝ)) := by
    rw [← Program.expect_map (EntropyVector.seedProgram n) (blockBits bound block)
        (fun bits : Fin k → Bool => ((CoinCount.count bits%2 : Nat) : ℝ)),
      Program.expect_eq_integral,Program.expect_eq_integral,Program.law_map,blockBits_law]
  have hf := funext (fun source => congrArg (fun value : Nat => ((value%2 : Nat) : ℝ))
    (countUp_as_bits bound block source))
  rw [hf,he,CoinCount.expect_parity k hk]

theorem units_expect {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) (block : Fin B) :
    (EntropyVector.seedProgram n).expect
      (fun source => (units k (countUp (entropy bound source block)) : ℝ)) =
      ((k : ℝ)+(biasSign k : ℝ))/4 := by
  have hp (source : EntropyVector.Words n) := double_units_cast k (countUp (entropy bound source block))
  have h := congrArg (fun f : EntropyVector.Words n → ℝ => (EntropyVector.seedProgram n).expect f) (funext hp)
  rw [Program.expect_mul,Program.expect_add,Program.expect_mul,countUp_expect,countParity_expect bound hk] at h
  linarith

theorem totalUnits_expect {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) :
    (EntropyVector.seedProgram n).expect (fun source => (totalUnits bound source : ℝ)) =
      (B : ℝ)*((k : ℝ)+(biasSign k : ℝ))/4 := by
  have hf : (fun source => (totalUnits bound source : ℝ)) =
      (fun source => ∑ i : Fin B, (units k (countUp (entropy bound source i)) : ℝ)) := by
    funext source
    simp only [totalUnits,Nat.cast_sum]
  rw [hf,Program.expect_sum]
  have hw (i : Fin B) := units_expect bound hk i
  simp only [hw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

noncomputable def roundingError {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (source : EntropyVector.Words n) : ℝ := 2*(totalUnits bound source : ℝ)-(B : ℝ)*(k : ℝ)/2

theorem rationalError_cast {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    (rationalError bound source : ℝ) = roundingError bound source := by
  unfold rationalError roundingError
  push_cast
  rfl

theorem roundingError_mean {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) :
    (EntropyVector.seedProgram n).expect (roundingError bound) = (biasSign k : ℝ)*(B : ℝ)/2 := by
  unfold roundingError
  rw [Program.expect_sub,Program.expect_mul,Program.expect_const,totalUnits_expect bound hk]
  ring

theorem totalUnits_double_le {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    2*totalUnits bound source ≤ B*(k+1) := by
  unfold totalUnits
  rw [Finset.mul_sum]
  calc
    (∑ i : Fin B, 2*units k (countUp (entropy bound source i))) ≤ ∑ _i : Fin B, (k+1) :=
      Finset.sum_le_sum (fun i _ => units_bound k _ (countUp_le _))
    _ = B*(k+1) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem roundingError_bounds {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    -(B : ℝ)*(k : ℝ)/2 ≤ roundingError bound source ∧
      roundingError bound source ≤ (B : ℝ)*((k : ℝ)/2+1) := by
  have hu := totalUnits_double_le bound source
  have huc : 2*(totalUnits bound source : ℝ) ≤ (B : ℝ)*((k : ℝ)+1) := by exact_mod_cast hu
  have hl : 0 ≤ (totalUnits bound source : ℝ) := Nat.cast_nonneg _
  unfold roundingError
  constructor <;> nlinarith

theorem biasSign_sq (k : Nat) : (biasSign k : ℝ)^2 = 1 := by
  unfold biasSign
  split_ifs <;> norm_num

theorem directed_error_le {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    (biasSign k : ℝ)*roundingError bound source ≤ (B : ℝ)*((k : ℝ)/2+1) := by
  have h := roundingError_bounds bound source
  unfold biasSign
  split_ifs <;> norm_num only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul]
  · have hb : 0 ≤ (B : ℝ) := Nat.cast_nonneg _
    nlinarith [h.1]
  · exact h.2

end Stochastic.SRGeneralInput
