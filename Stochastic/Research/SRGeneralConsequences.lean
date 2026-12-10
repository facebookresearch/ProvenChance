-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRGeneralLaw

@[expose] public section

/-! The actual k-wise execution has quadratic mean squared error and a
non-vanishing probability of error linear in the number of fixed input blocks.
The bias has alternating sign as the independence order changes. -/

namespace Stochastic.SRGeneralInput

open Numeric.SRIEEE Numeric.SRBlock
open MeasureTheory
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem error_second_moment {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) :
    (B : ℝ)^2/4 ≤ (EntropyVector.seedProgram n).expect (fun source => roundingError bound source^2) := by
  let mean : ℝ := (biasSign k : ℝ)*(B : ℝ)/2
  have hm : (EntropyVector.seedProgram n).expect (roundingError bound) = mean :=
    roundingError_mean bound hk
  have h := (EntropyVector.seedProgram n).expect_nonneg
    (fun source => sq_nonneg (roundingError bound source-mean))
  have hf : (fun source => (roundingError bound source-mean)^2) =
      (fun source => (roundingError bound source^2+(-2*mean)*roundingError bound source)+mean^2) := by
    funext source
    ring
  rw [hf,Program.expect_add,Program.expect_add,Program.expect_mul,hm,Program.expect_const] at h
  have hs : mean^2 = (B : ℝ)^2/4 := by
    unfold mean
    rw [div_pow,mul_pow,biasSign_sq]
    norm_num
  nlinarith

theorem measurable_error {B k n : Nat} (bound : B*(k+1) ≤ n*2) : Measurable (roundingError bound) := by
  let f : (Fin (n*2) → Fin BinaryGenerator.cardinal) → ℝ := fun values =>
    2*(∑ i : Fin B, units k (countUp (codeEntropy
      (CompletionLaw.reshape B k BinaryGenerator.cardinal (fun j => values (Fin.castLE bound j)) i))) : Nat)-
      (B : ℝ)*(k : ℝ)/2
  have he : roundingError bound = f ∘ BinaryGenerator.wordEquiv n := rfl
  rw [he]
  exact (Measurable.of_discrete (f := f)).comp (BinaryGenerator.measurable_wordEquiv n)

noncomputable def linearLoss {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (source : EntropyVector.Words n) : ℝ :=
  if (B : ℝ)/4 ≤ (biasSign k : ℝ)*roundingError bound source then 1 else 0

theorem linearLoss_probability {B k n : Nat} (bound : B*(k+1) ≤ n*2) :
    (EntropyVector.seedProgram n).expect (linearLoss bound) =
      (EntropyVector.seedProgram n).law.toMeasure.real
        {source | (B : ℝ)/4 ≤ (biasSign k : ℝ)*roundingError bound source} := by
  have hm := (measurable_error bound).const_mul (biasSign k : ℝ)
  have hs := measurableSet_le (measurable_const (a := (B : ℝ)/4)) hm
  have hf : linearLoss bound =
      {source | (B : ℝ)/4 ≤ (biasSign k : ℝ)*roundingError bound source}.indicator (fun _ => (1 : ℝ)) := by
    funext source
    simp only [linearLoss,Set.indicator_apply,Set.mem_ofPred_eq]
  rw [Program.expect_eq_integral,hf,integral_indicator_const 1 hs]
  simp only [smul_eq_mul,mul_one]

theorem directed_error_mean {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) :
    (EntropyVector.seedProgram n).expect
      (fun source => (biasSign k : ℝ)*roundingError bound source) = (B : ℝ)/2 := by
  rw [Program.expect_mul,roundingError_mean bound hk]
  calc
    _ = (biasSign k : ℝ)^2*(B : ℝ)/2 := by ring
    _ = _ := by rw [biasSign_sq,one_mul]

theorem linear_error_probability {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) (hB : 0 < B) :
    (1 : ℝ)/(2*(k : ℝ)+3) ≤ (EntropyVector.seedProgram n).law.toMeasure.real
      {source | (B : ℝ)/4 ≤ (biasSign k : ℝ)*roundingError bound source} := by
  have hp : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpoint (source : EntropyVector.Words n) :
      (biasSign k : ℝ)*roundingError bound source ≤
        (B : ℝ)/4+((B : ℝ)*(2*(k : ℝ)+3)/4)*linearLoss bound source := by
    have he := directed_error_le bound source
    unfold linearLoss
    split_ifs with h
    · nlinarith
    · have hn := lt_of_not_ge h
      nlinarith
  have h := (EntropyVector.seedProgram n).expect_mono hpoint
  rw [directed_error_mean bound hk,Program.expect_add,Program.expect_const,Program.expect_mul,
    linearLoss_probability] at h
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*(k : ℝ)+3)).mpr
  have hc : (B : ℝ)*1 ≤ (B : ℝ)*((2*(k : ℝ)+3)*
      (EntropyVector.seedProgram n).law.toMeasure.real
        {source | (B : ℝ)/4 ≤ (biasSign k : ℝ)*roundingError bound source}) := by nlinarith
  have hh := le_of_mul_le_mul_left hc hp
  simpa only [mul_comm] using hh

end Stochastic.SRGeneralInput
