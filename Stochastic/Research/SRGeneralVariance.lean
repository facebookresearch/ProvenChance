-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRGeneralConsequences
public import Stochastic.Research.SRFixedVariance
public import Stochastic.Numeric.SRLinearSigns
public import Stochastic.Randomness.CompletionSignFamily
public import Stochastic.Statistics.FiniteCantelli

@[expose] public section

/-! Exact centered moments of the executed k-wise recursive SR family.
The centered error is a linear sum of the active word signs. For k ≥ 2 its
variance is `B*(k+1)/4`; for k ≥ 4 its fourth moment is also exact. These
identities use the complete native word laws and do not assume independence
of adaptive rounding errors. -/

namespace Stochastic.SRGeneralInput

open Numeric.SRBlock
open MeasureTheory
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def activeSite {B k : Nat} (index : Fin (B*(k+1))) : Fin B × Fin (k+2) :=
  let pair : Fin B × Fin (k+1) := finProdFinEquiv.symm index
  (pair.1,Fin.castLE (by omega : k+1 ≤ k+2) pair.2)

theorem activeSite_injective {B k : Nat} :
    Function.Injective (activeSite (B := B) (k := k)) := by
  intro i j h
  apply (finProdFinEquiv : Fin B × Fin (k+1) ≃ Fin (B*(k+1))).symm.injective
  exact Prod.ext (congrArg (fun site : Fin B × Fin (k+2) => site.1) h)
    (Fin.ext (congrArg (fun site : Fin B × Fin (k+2) => site.2.val) h))

theorem sign_eq_residue (value : Fin BinaryGenerator.cardinal) :
    Rademacher.sign (RademacherFamily.select value) =
      2*((value.val%2 : Nat) : ℝ)-1 := by
  simpa only [BitVec.toFin_ofFin,BitVec.toNat_ofFin] using
    SRFixedInput.sign_eq_parity (BitVec.ofFin value)

theorem sign_eq_entropy {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (source : EntropyVector.Words n) (block : Fin B) (site : Fin (k+2)) :
    CompletionSignFamily.sign bound (block,site) source =
      2*((entropy bound source block site%2 : Nat) : ℝ)-1 := by
  exact sign_eq_residue (NativeCompletion.code
    (CompletionLaw.reshape B k BinaryGenerator.cardinal (NativeCompletion.coefficients bound source) block) site)

theorem block_centered_linear {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (source : EntropyVector.Words n) (block : Fin B) :
    2*(units k (countUp (entropy bound source block)) : ℝ)-((k : ℝ)+(biasSign k : ℝ))/2 =
      -(1/2 : ℝ)*(∑ i : Fin (k+1), CompletionSignFamily.sign bound
        (block,Fin.castLE (by omega : k+1 ≤ k+2) i) source) := by
  have hsum : (∑ i : Fin (k+1), CompletionSignFamily.sign bound
      (block,Fin.castLE (by omega : k+1 ≤ k+2) i) source) =
        ∑ i : Fin (k+1), (2*((entropy bound source block
          (Fin.castLE (by omega : k+1 ≤ k+2) i)%2 : Nat) : ℝ)-1) :=
    Finset.sum_congr rfl (fun i _ => sign_eq_entropy bound source block _)
  exact (Numeric.SRBlock.centered_units_residues (entropy bound source block)
    (entropy_parity bound source block)).trans
      (congrArg (fun value : ℝ => -(1/2 : ℝ)*value) hsum.symm)

theorem active_sum {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    (∑ i : Fin (B*(k+1)), CompletionSignFamily.sign bound (activeSite i) source) =
      ∑ block : Fin B, ∑ j : Fin (k+1), CompletionSignFamily.sign bound
        (block,Fin.castLE (by omega : k+1 ≤ k+2) j) source := by
  calc
    _ = ∑ pair : Fin B × Fin (k+1),
        CompletionSignFamily.sign bound (activeSite (finProdFinEquiv pair)) source :=
      ((finProdFinEquiv : Fin B × Fin (k+1) ≃ Fin (B*(k+1))).sum_comp _).symm
    _ = _ := by simp only [Fintype.sum_prod_type,activeSite,Equiv.symm_apply_apply]

theorem centered_linear {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2 =
      ∑ i : Fin (B*(k+1)), -(1/2 : ℝ)*CompletionSignFamily.sign bound (activeSite i) source := by
  calc
    _ = ∑ block : Fin B,
        (2*(units k (countUp (entropy bound source block)) : ℝ)-((k : ℝ)+(biasSign k : ℝ))/2) := by
      simp only [roundingError,totalUnits,Nat.cast_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ = ∑ block : Fin B, -(1/2 : ℝ)*(∑ j : Fin (k+1), CompletionSignFamily.sign bound
        (block,Fin.castLE (by omega : k+1 ≤ k+2) j) source) :=
      Finset.sum_congr rfl (fun block _ => block_centered_linear bound source block)
    _ = _ := by simp only [← Finset.mul_sum,active_sum]

theorem centered_mean {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k) :
    (EntropyVector.seedProgram n).expect
      (fun source => roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2) = 0 := by
  rw [Program.expect_sub,roundingError_mean bound hk,Program.expect_const]
  ring

theorem centered_second_moment {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 2 ≤ k) :
    (EntropyVector.seedProgram n).expect
      (fun source => (roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2)^2) =
        (B : ℝ)*((k : ℝ)+1)/4 := by
  have hf : (fun source => (roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2)^2) =
      fun source => (∑ i : Fin (B*(k+1)),
        -(1/2 : ℝ)*CompletionSignFamily.sign bound (activeSite i) source)^2 := by
    funext source
    rw [centered_linear]
  rw [hf,Program.expect_eq_integral,CompletionSignFamily.second_moment bound hk _ activeSite_injective]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  ring

theorem centered_fourth_moment {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 4 ≤ k) :
    (EntropyVector.seedProgram n).expect
      (fun source => (roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2)^4) =
        (3*((B : ℝ)*((k : ℝ)+1))^2-2*(B : ℝ)*((k : ℝ)+1))/16 := by
  have hf : (fun source => (roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2)^4) =
      fun source => (∑ i : Fin (B*(k+1)),
        -(1/2 : ℝ)*CompletionSignFamily.sign bound (activeSite i) source)^4 := by
    funext source
    rw [centered_linear]
  rw [hf,Program.expect_eq_integral,CompletionSignFamily.weighted_moment bound (by omega) _
    activeSite_injective _ hk,Rademacher.fourth_moment]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  ring

theorem error_second_moment_exact {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 2 ≤ k) :
    (EntropyVector.seedProgram n).expect (fun source => roundingError bound source^2) =
      ((B : ℝ)^2+(B : ℝ)*((k : ℝ)+1))/4 := by
  have hb : ((biasSign k : ℝ)*(B : ℝ)/2)^2 = (B : ℝ)^2/4 := by
    rw [div_pow,mul_pow,biasSign_sq]
    ring
  have hf : (fun source => (roundingError bound source-(biasSign k : ℝ)*(B : ℝ)/2)^2) =
      fun source => (roundingError bound source^2-(biasSign k : ℝ)*(B : ℝ)*roundingError bound source)+
        (B : ℝ)^2/4 := by
    funext source
    nlinarith [hb]
  have h := centered_second_moment bound hk
  rw [hf,Program.expect_add,Program.expect_sub,Program.expect_mul,
    roundingError_mean bound (by omega),Program.expect_const] at h
  nlinarith [hb]

end Stochastic.SRGeneralInput
