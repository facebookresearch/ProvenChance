-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRFixedConsequences
public import Stochastic.Numeric.SRLinearError
public import Stochastic.Randomness.SRSignFamily

@[expose] public section

/-! Exact variance of the executed, pairwise-seeded SR counterexample.
Its centered error is linear in three word bits per block. Pairwise
independence suffices; independence of the block-win indicators is not used. -/

namespace Stochastic.SRFixedInput

open MeasureTheory
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem sign_eq_parity (word : BinaryField.Word) :
    Rademacher.sign (RademacherFamily.select word.toFin) =
      2*((word.toNat%2 : Nat) : ℝ)-1 := by
  have hc : (up word.toNat : ℝ)+((word.toNat%2 : Nat) : ℝ) = 1 := by
    exact_mod_cast up_complement word.toNat
  have hu : (up word.toNat : ℝ) =
      if RademacherFamily.select word.toFin then 0 else 1 := by
    exact_mod_cast up_bit word
  cases hb : RademacherFamily.select word.toFin <;> simp [hb] at hu
  all_goals
    norm_num [Rademacher.sign]
    have hReal := congrArg (fun value : Nat => (value : ℝ)) hu
    simp only [Nat.cast_zero,Nat.cast_one] at hReal
    linarith only [hc,hReal]

theorem block_centered_residues (e : Fin 4 → Nat)
    (hparity : e 2%2 = (e 0%2+e 1%2)%2) :
    2*(win e : ℝ)-1/2 = -(1/2 : ℝ)*(∑ j : Fin 3,
      (2*((e (Fin.castLE (by decide : 3 ≤ 4) j)%2 : Nat) : ℝ)-1)) := by
  have hcount : Numeric.SRBlock.countUp e = up (e 0)+up (e 1) := by
    rw [Numeric.SRBlock.countUp_eq_sum,Fin.sum_univ_two]
    rfl
  have hu : Numeric.SRBlock.units 2 (Numeric.SRBlock.countUp e) = win e := by
    rw [hcount]
    change (up (e 0)+up (e 1))/2 = up (e 0)*up (e 1)
    simpa only [Nat.mul_zero,Nat.zero_add] using up_div 0 (e 0) (e 1)
  have hp : e ⟨2,by decide⟩%2 = (2+Numeric.SRBlock.countUp e)%2 := by
    have h0 := up_complement (e 0)
    have h1 := up_complement (e 1)
    change e 2%2 = (2+Numeric.SRBlock.countUp e)%2
    rw [hcount]
    omega
  have hlinear := Numeric.SRBlock.centered_units_linear e hp
  have hprefix : Numeric.SRBlock.prefixBitCount e = e 0%2+e 1%2 := by
    rw [Numeric.SRBlock.prefixBitCount,Fin.sum_univ_two]
    rfl
  rw [hu,Numeric.SRBlock.activeBitCount,hprefix,Nat.cast_add,Nat.cast_add] at hlinear
  norm_num [Numeric.SRBlock.biasSign] at hlinear
  rw [Fin.sum_univ_three]
  change 2*(win e : ℝ)-1/2 =
    -(1/2 : ℝ)*((2*((e 0%2 : Nat) : ℝ)-1)+
      (2*((e 1%2 : Nat) : ℝ)-1)+(2*((e 2%2 : Nat) : ℝ)-1))
  linarith

theorem block_centered_linear {B : Nat} (horizon : B ≤ 2^30)
    (source : EntropyVector.Words 1) (i : Fin B) :
    2*(win (entropy horizon source i) : ℝ)-1/2 =
      -(1/2 : ℝ)*(∑ j : Fin 3, SRSignFamily.sign
        (SRSeed.point (Fin.castLE horizon i) (Fin.castLE (by decide : 3 ≤ 4) j)) source) := by
  have hsum : (∑ j : Fin 3, SRSignFamily.sign
      (SRSeed.point (Fin.castLE horizon i) (Fin.castLE (by decide : 3 ≤ 4) j)) source) =
        ∑ j : Fin 3, (2*((entropy horizon source i
          (Fin.castLE (by decide : 3 ≤ 4) j)%2 : Nat) : ℝ)-1) := by
    apply Finset.sum_congr rfl
    intro j _
    exact sign_eq_parity (SRSeed.word source (SRSeed.point (Fin.castLE horizon i)
      (Fin.castLE (by decide : 3 ≤ 4) j)))
  exact (block_centered_residues (entropy horizon source i) (entropy_parity horizon source i)).trans
    (congrArg (fun value : ℝ => -(1/2 : ℝ)*value) hsum.symm)

def activeSite {B : Nat} (horizon : B ≤ 2^30) (index : Fin (B*3)) : Fin BinaryGenerator.cardinal :=
  let pair : Fin B × Fin 3 := finProdFinEquiv.symm index
  SRSeed.point (Fin.castLE horizon pair.1) (Fin.castLE (by decide : 3 ≤ 4) pair.2)

theorem activeSite_injective {B : Nat} (horizon : B ≤ 2^30) : Function.Injective (activeSite horizon) := by
  intro i j h
  apply (finProdFinEquiv : Fin B × Fin 3 ≃ Fin (B*3)).symm.injective
  have hp := SRSeed.point_injective
    (a₁ := (Fin.castLE horizon (finProdFinEquiv.symm i).1,
      Fin.castLE (by decide : 3 ≤ 4) (finProdFinEquiv.symm i).2))
    (a₂ := (Fin.castLE horizon (finProdFinEquiv.symm j).1,
      Fin.castLE (by decide : 3 ≤ 4) (finProdFinEquiv.symm j).2)) h
  exact Prod.ext ((Fin.castLE_injective horizon) (congrArg Prod.fst hp))
    ((Fin.castLE_injective (by decide : 3 ≤ 4)) (congrArg Prod.snd hp))

theorem active_sum {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    (∑ i : Fin (B*3), SRSignFamily.sign (activeSite horizon i) source) =
      ∑ b : Fin B, ∑ j : Fin 3, SRSignFamily.sign
        (SRSeed.point (Fin.castLE horizon b) (Fin.castLE (by decide : 3 ≤ 4) j)) source := by
  calc
    _ = ∑ pair : Fin B × Fin 3,
        SRSignFamily.sign (activeSite horizon (finProdFinEquiv pair)) source :=
      ((finProdFinEquiv : Fin B × Fin 3 ≃ Fin (B*3)).sum_comp _).symm
    _ = _ := by simp only [Fintype.sum_prod_type,activeSite,Equiv.symm_apply_apply]

theorem centered_linear {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    roundingError horizon source+(B : ℝ)/2 =
      ∑ i : Fin (B*3), -(1/2 : ℝ)*SRSignFamily.sign (activeSite horizon i) source := by
  calc
    _ = ∑ b : Fin B, (2*(win (entropy horizon source b) : ℝ)-1/2) := by
      simp only [roundingError,wins,Nat.cast_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ = ∑ b : Fin B, -(1/2 : ℝ)*(∑ j : Fin 3, SRSignFamily.sign
        (SRSeed.point (Fin.castLE horizon b) (Fin.castLE (by decide : 3 ≤ 4) j)) source) :=
      Finset.sum_congr rfl (fun b _ => block_centered_linear horizon source b)
    _ = _ := by simp only [← Finset.mul_sum,active_sum]

theorem centered_second_moment {B : Nat} (horizon : B ≤ 2^30) :
    (EntropyVector.seedProgram 1).expect
      (fun source => (roundingError horizon source+(B : ℝ)/2)^2) = 3*(B : ℝ)/4 := by
  have hf : (fun source => (roundingError horizon source+(B : ℝ)/2)^2) =
      fun source => (∑ i : Fin (B*3), -(1/2 : ℝ)*SRSignFamily.sign (activeSite horizon i) source)^2 := by
    funext source
    rw [centered_linear]
  rw [hf,Program.expect_eq_integral,SRSignFamily.second_moment _ (activeSite_injective horizon)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem error_second_moment_exact {B : Nat} (horizon : B ≤ 2^30) :
    (EntropyVector.seedProgram 1).expect (fun source => roundingError horizon source^2) =
      ((B : ℝ)^2+3*(B : ℝ))/4 := by
  have h := centered_second_moment horizon
  have hf : (fun source => (roundingError horizon source+(B : ℝ)/2)^2) =
      fun source => (roundingError horizon source^2+(B : ℝ)*roundingError horizon source)+(B : ℝ)^2/4 := by
    funext source
    ring
  rw [hf,Program.expect_add,Program.expect_add,Program.expect_mul,error_mean,Program.expect_const] at h
  linarith

theorem centered_mean {B : Nat} (horizon : B ≤ 2^30) :
    (EntropyVector.seedProgram 1).expect
      (fun source => roundingError horizon source+(B : ℝ)/2) = 0 := by
  rw [Program.expect_add,error_mean,Program.expect_const]
  ring

theorem shifted_centered_second_moment {B : Nat} (horizon : B ≤ 2^30) :
    (EntropyVector.seedProgram 1).expect
      (fun source => (roundingError horizon source+(B : ℝ)/2+3)^2) = 3*(B : ℝ)/4+9 := by
  have hf : (fun source => (roundingError horizon source+(B : ℝ)/2+3)^2) =
      fun source => ((roundingError horizon source+(B : ℝ)/2)^2+
        6*(roundingError horizon source+(B : ℝ)/2))+9 := by
    funext source
    ring
  rw [hf,Program.expect_add,Program.expect_add,Program.expect_mul,centered_mean,
    centered_second_moment,Program.expect_const]
  ring

theorem linear_error_probability_cantelli {B : Nat} (horizon : B ≤ 2^30) :
    (B : ℝ)/((B : ℝ)+12) ≤ (EntropyVector.seedProgram 1).law.toMeasure.real
      {source | roundingError horizon source ≤ -(B : ℝ)/4} := by
  have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hpoint (source : EntropyVector.Words 1) :
      ((B : ℝ)/4+3)^2*(1-linearLoss horizon source) ≤
        (roundingError horizon source+(B : ℝ)/2+3)^2 := by
    unfold linearLoss
    split_ifs with h
    · simp only [sub_self,mul_zero]
      exact sq_nonneg _
    · simp only [sub_zero,mul_one]
      have hn := lt_of_not_ge h
      have hp : (0 : ℝ) ≤ (B : ℝ)/4+3 := by positivity
      nlinarith [sq_nonneg (roundingError horizon source+(B : ℝ)/2+3-((B : ℝ)/4+3))]
  have h := (EntropyVector.seedProgram 1).expect_mono hpoint
  rw [Program.expect_mul,Program.expect_sub,Program.expect_const,linearLoss_probability,
    shifted_centered_second_moment] at h
  have hpos : (0 : ℝ) < ((B : ℝ)/4+3)^2 := by positivity
  have hden : (B : ℝ)+12 ≠ 0 := by positivity
  apply le_of_mul_le_mul_left (a := ((B : ℝ)/4+3)^2) _ hpos
  have hid : ((B : ℝ)/4+3)^2*((B : ℝ)/((B : ℝ)+12)) =
      ((B : ℝ)/4+3)^2-(3*(B : ℝ)/4+9) := by
    field_simp [hden]
    ring
  rw [hid]
  linarith

theorem linear_error_probability_sharp {B : Nat} (horizon : B ≤ 2^30) (hB : 0 < B) :
    max ((1 : ℝ)/3) ((B : ℝ)/((B : ℝ)+12)) ≤
      (EntropyVector.seedProgram 1).law.toMeasure.real
        {source | roundingError horizon source ≤ -(B : ℝ)/4} :=
  max_le (linear_error_probability horizon hB) (linear_error_probability_cantelli horizon)

end Stochastic.SRFixedInput
