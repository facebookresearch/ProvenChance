-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.EntropyVector
public import Stochastic.Randomness.Polynomial
public import Batteries.Data.BitVec.Lemmas
public import Mathlib.Data.BitVec

@[expose] public section

/-! Bit queries on a complete jointly sourced word vector. The codec is a
bijection onto its full bit vector, and selecting any distinct bit positions
has the exact IID fair-coin law. No generator expands a shorter seed here. -/

namespace Stochastic.EntropyBits

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

def bitEquiv (n : Nat) : BitVec n ≃ (Fin n → Bool) where
  toFun word i := word.getLsbD i.val
  invFun bits := BitVec.ofFnLE bits
  left_inv word := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ofFnLE, hi, ↓reduceDIte]
  right_inv bits := by
    funext i
    simp only [BitVec.getLsbD_ofFnLE, i.isLt, ↓reduceDIte]

def wordEquiv : UInt64 ≃ (Fin 64 → Bool) :=
  SplitMix.finEquiv.trans (BitVec.equivFin.symm.toEquiv.trans (bitEquiv 64))

def vectorEquiv (n : Nat) : EntropyVector.Words n ≃ (Fin (n*64) → Bool) where
  toFun source position :=
    let pair := finProdFinEquiv.symm position
    wordEquiv (source pair.1) pair.2
  invFun bits word := wordEquiv.symm (fun position => bits (finProdFinEquiv (word,position)))
  left_inv source := by
    funext word
    simp only [Equiv.symm_apply_apply]
  right_inv bits := by
    funext position
    obtain ⟨⟨word,bit⟩,rfl⟩ := finProdFinEquiv.surjective position
    simp

def bitProgram (n : Nat) : Program (Fin n → Bool) := Program.iid n Program.coin

theorem coin_mass (bit : Bool) : Program.coin.law bit = (2 : ℝ≥0∞)⁻¹ := by
  cases bit <;>
    simp [Program.coin, Program.law_map, PMF.map_apply, Program.law_uniform,
      uniformLaw_apply, Fin.sum_univ_two]

theorem bit_mass (n : Nat) (bits : Fin n → Bool) :
    (bitProgram n).law bits = ((2 : ℝ≥0∞)⁻¹)^n := by
  simp only [bitProgram, Program.law_iid_apply, coin_mass, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem vector_law (n : Nat) :
    (EntropyVector.seedProgram n).law.map (vectorEquiv n) = (bitProgram (n*64)).law := by
  ext bits
  rw [PairwiseGenerator.map_equiv_apply, EntropyVector.seed_mass, bit_mass]
  have hsize : (UInt64.size : ℝ≥0∞) = (2 : ℝ≥0∞)^64 := by norm_num [UInt64.size]
  rw [hsize, ENNReal.inv_pow, ← pow_mul, Nat.mul_comm 64 n]

/-- Each selected coordinate is a fresh reference bit, including arbitrary
nonconsecutive queries. The injection is the finite query-budget contract. -/
theorem selected_law {n m : Nat} (select : Fin m ↪ Fin (n*64)) :
    (EntropyVector.seedProgram n).law.map
      (fun source i => vectorEquiv n source (select i)) = (bitProgram m).law := by
  have h := congrArg (fun law : PMF (Fin (n*64) → Bool) => law.map
    (fun bits i => bits (select i))) (vector_law n)
  simp only [PMF.map_comp, Function.comp_def] at h
  rw [h]
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (Measurable.of_discrete)]
  have hi : iIndepFun (fun (i : Fin m) (bits : Fin (n*64) → Bool) => bits (select i))
      (bitProgram (n*64)).law.toMeasure :=
    iIndepFun.precomp select.injective (Program.independent_iid (n*64) Program.coin)
  rw [hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply (select i)).aemeasurable)]
  simp only [bitProgram, Program.law_iid_toMeasure]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin (n*64) => Program.coin.law.toMeasure) (select i)).map_eq

def takeBits {n : Nat} (m : Nat) (hm : m ≤ n*64) (source : EntropyVector.Words n) : Fin m → Bool :=
  fun i => vectorEquiv n source (Fin.castLE hm i)

theorem takeBits_zero {n : Nat} (m : Nat) (hm : m ≤ n*64) :
    takeBits m hm (fun _ => (0 : UInt64)) = (fun _ => false) := by
  funext i
  with_unfolding_all
    change (0#64).getLsbD ((finProdFinEquiv.symm (Fin.castLE hm i)).2.val) = false
  simp only [BitVec.getLsbD_zero]

theorem ofFnLE_false (m : Nat) : BitVec.ofFnLE (fun _ : Fin m => false) = 0#m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofFnLE,hi,↓reduceDIte,BitVec.getLsbD_zero]

theorem takeBits_law {n : Nat} (m : Nat) (hm : m ≤ n*64) :
    (EntropyVector.seedProgram n).law.map (takeBits m hm) = (bitProgram m).law :=
  selected_law ⟨Fin.castLE hm,Fin.castLE_injective hm⟩

def ticket {n : Nat} (m : Nat) (hm : m ≤ n*64) (source : EntropyVector.Words n) : Fin (2^m) :=
  (BitVec.ofFnLE (takeBits m hm source)).toFin

theorem ticket_zero {n : Nat} (m : Nat) (hm : m ≤ n*64) :
    ticket m hm (fun _ => (0 : UInt64)) = ⟨0,Nat.two_pow_pos m⟩ := by
  rw [ticket,takeBits_zero,ofFnLE_false]
  apply Fin.ext
  change (0#m).toNat = 0
  simp only [BitVec.toNat_ofNat,Nat.zero_mod]

theorem ticket_law {n : Nat} (m : Nat) (hm : m ≤ n*64) :
    (EntropyVector.seedProgram n).law.map (ticket m hm) =
      (Program.uniform (2^m) (Nat.two_pow_pos m)).law := by
  have h := congrArg (fun law : PMF (Fin m → Bool) => law.map
    (fun bits => (BitVec.ofFnLE bits).toFin)) (takeBits_law m hm)
  simp only [PMF.map_comp, Function.comp_def] at h
  change _ = _ at h
  rw [show (ticket m hm) = fun source => (BitVec.ofFnLE (takeBits m hm source)).toFin from rfl]
  rw [h]
  let encoding : (Fin m → Bool) ≃ Fin (2^m) := (bitEquiv m).symm.trans BitVec.equivFin.toEquiv
  change (bitProgram m).law.map encoding = _
  ext code
  rw [PairwiseGenerator.map_equiv_apply, bit_mass, Program.law_uniform, uniformLaw_apply,
    Nat.cast_pow, ENNReal.inv_pow]
  simp only [Nat.cast_ofNat]

end Stochastic.EntropyBits
