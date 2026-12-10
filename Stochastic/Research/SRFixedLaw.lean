-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRFixedInput
public import Stochastic.Randomness.RademacherFamily

@[expose] public section

/-! A fixed-input counterexample to square-root error growth under pairwise
independent stochastic-rounding words. The law is the complete uniform
64-bit source law, transported through the executed binary-field counter.
The output is FloatLib's stored binary64 model at every operation. -/

namespace Stochastic.SRFixedInput

open MeasureTheory
open Numeric.SRIEEE
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem winsFrom_eq_sum {B : Nat} (entropy : Fin B → Fin 4 → Nat)
    (count start : Nat) (bound : start+count ≤ B) :
    winsFrom entropy count start bound =
      ∑ i : Fin count, win (entropy ⟨start+i.val,by have hi := i.isLt; omega⟩) := by
  induction count generalizing start with
  | zero => simp only [winsFrom,Fin.sum_univ_zero]
  | succ count ih =>
    rw [winsFrom,ih,Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

def wins {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) : Nat :=
  ∑ i : Fin B, win (entropy horizon source i)

theorem wins_eq {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    wins horizon source = winsFrom (entropy horizon source) B 0 (by omega) := by
  rw [winsFrom_eq_sum]
  unfold wins
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun j : Fin B => win (entropy horizon source j))
    (Fin.ext (Nat.zero_add i.val).symm)

theorem wins_le {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    wins horizon source ≤ B := by
  rw [wins_eq]
  exact winsFrom_le _ _ _ _

theorem up_bit (word : BinaryField.Word) :
    up word.toNat = if RademacherFamily.select word.toFin then 0 else 1 := by
  have h : word.toNat%2 = 0 ↔ RademacherFamily.select word.toFin = false := by
    simp only [RademacherFamily.select,BitVec.ofFin_toFin,BitVec.getLsbD]
    exact Nat.mod_two_eq_zero_iff_testBit_zero
  cases hb : RademacherFamily.select word.toFin <;> simp [up,h,hb]

def blockBits (block : Fin (2^30)) (source : EntropyVector.Words 1) : Fin 2 → Bool :=
  fun j => RademacherFamily.select
    (SRSeed.word source (SRSeed.point block (Fin.castLE (by decide : 2 ≤ 4) j))).toFin

theorem blockBits_law (block : Fin (2^30)) :
    (EntropyVector.seedProgram 1).law.map (blockBits block) = (Program.iid 2 Program.coin).law := by
  unfold blockBits
  let sites : Fin 2 → Fin BinaryGenerator.cardinal :=
    fun j => SRSeed.point block (Fin.castLE (by decide : 2 ≤ 4) j)
  have hinj : Function.Injective sites := by
    intro j k h
    have hp := SRSeed.point_injective
      (a₁ := (block,Fin.castLE (by decide : 2 ≤ 4) j))
      (a₂ := (block,Fin.castLE (by decide : 2 ≤ 4) k)) h
    exact (Fin.castLE_injective (by decide : 2 ≤ 4)) (congrArg Prod.snd hp)
  have h := congrArg (fun law : PMF (Fin 2 → Fin BinaryGenerator.cardinal) =>
      law.map (fun values i => RademacherFamily.select (values i)))
    (SRSeed.tuple_law sites hinj (by decide))
  have hs :
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive 2).law.map
        (fun values i => RademacherFamily.select (values i)) = (Program.iid 2 Program.coin).law := by
    rw [FinitePolynomial.seedProgram,← Program.law_map,Program.iid_map]
    ext bits
    simp only [Program.law_iid_apply,Program.law_map,RademacherFamily.select_uniform]
  have hc := h.trans hs
  simpa only [PMF.map_comp,Function.comp_def,sites] using hc

noncomputable def winValue (bits : Fin 2 → Bool) : ℝ :=
  (if bits 0 then 0 else 1)*(if bits 1 then 0 else 1)

theorem coin_win : (Program.iid 2 Program.coin).expect winValue = 1/4 := by
  simp only [Program.iid,Program.expect_bind,Rademacher.coin_expect,Program.expect_map,
    Program.expect_pure,winValue,Fin.cons_zero,
    Bool.false_eq_true,↓reduceIte,zero_mul,one_mul]
  norm_num

theorem win_as_word_bits (words : Fin 4 → BinaryField.Word) :
    (win (fun j => (words j).toNat) : ℝ) =
      winValue (fun j : Fin 2 => RademacherFamily.select
        (words (Fin.castLE (by decide : 2 ≤ 4) j)).toFin) := by
  unfold win
  rw [Nat.cast_mul,up_bit,up_bit]
  unfold winValue
  have h0 : Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2) = (0 : Fin 4) := by decide
  have h1 : Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2) = (1 : Fin 4) := by decide
  simp only [h0,h1,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

theorem win_as_bits (block : Fin (2^30)) (source : EntropyVector.Words 1) :
    (win (fun j => (SRSeed.word source (SRSeed.point block j)).toNat) : ℝ) =
      winValue (blockBits block source) :=
  win_as_word_bits (fun j => SRSeed.word source (SRSeed.point block j))

theorem win_expect (block : Fin (2^30)) :
    (EntropyVector.seedProgram 1).expect
      (fun source => (win (fun j => (SRSeed.word source (SRSeed.point block j)).toNat) : ℝ)) = 1/4 := by
  have h := blockBits_law block
  have he : (EntropyVector.seedProgram 1).expect (fun source => winValue (blockBits block source)) =
      (Program.iid 2 Program.coin).expect winValue := by
    rw [← Program.expect_map,Program.expect_eq_integral,Program.expect_eq_integral,
      Program.law_map,h]
  have hf := funext (win_as_bits block)
  rw [hf,he,coin_win]

theorem wins_expect {B : Nat} (horizon : B ≤ 2^30) :
    (EntropyVector.seedProgram 1).expect (fun source => (wins horizon source : ℝ)) = (B : ℝ)/4 := by
  have hf : (fun source => (wins horizon source : ℝ)) =
      (fun source => ∑ i : Fin B, (win (entropy horizon source i) : ℝ)) := by
    funext source
    simp only [wins,Nat.cast_sum]
  rw [hf,Program.expect_sum]
  have hw (i : Fin B) :
      (EntropyVector.seedProgram 1).expect (fun source => (win (entropy horizon source i) : ℝ)) = 1/4 :=
    win_expect (Fin.castLE horizon i)
  simp only [hw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

noncomputable def roundingError {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) : ℝ :=
  2*(wins horizon source : ℝ)-(B : ℝ)

theorem error_mean {B : Nat} (horizon : B ≤ 2^30) :
    (EntropyVector.seedProgram 1).expect (roundingError horizon) = -(B : ℝ)/2 := by
  unfold roundingError
  rw [Program.expect_sub,Program.expect_mul,wins_expect,Program.expect_const]
  ring

theorem error_bounds {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    -(B : ℝ) ≤ roundingError horizon source ∧ roundingError horizon source ≤ (B : ℝ) := by
  have h0 : (0 : ℝ) ≤ (wins horizon source : ℝ) := by positivity
  have h1 : (wins horizon source : ℝ) ≤ B := by exact_mod_cast wins_le horizon source
  unfold roundingError
  constructor <;> linarith

theorem error_second_moment {B : Nat} (horizon : B ≤ 2^30) :
    (B : ℝ)^2/4 ≤ (EntropyVector.seedProgram 1).expect (fun source => roundingError horizon source^2) := by
  have h := (EntropyVector.seedProgram 1).expect_nonneg
    (fun source => sq_nonneg (roundingError horizon source+(B : ℝ)/2))
  have hf : (fun source => (roundingError horizon source+(B : ℝ)/2)^2) =
      (fun source => (roundingError horizon source^2+(B : ℝ)*roundingError horizon source)+(B : ℝ)^2/4) := by
    funext source
    ring
  rw [hf,Program.expect_add,Program.expect_add,Program.expect_mul,error_mean,Program.expect_const] at h
  nlinarith

end Stochastic.SRFixedInput
