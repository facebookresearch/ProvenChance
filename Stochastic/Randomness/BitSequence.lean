-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.EntropyBits

@[expose] public section

/-! Big-endian binary fractions and exact coordinate selection. Physical
word bits retain the established chronological order; big-endian changes
their interpretation as a fraction, with no change in their joint law. -/

namespace Stochastic.EntropyBits

open MeasureTheory
open scoped ENNReal

def reverseEquiv (n : Nat) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun bits i := bits i.rev
  invFun bits i := bits i.rev
  left_inv bits := by funext i; simp
  right_inv bits := by funext i; simp

def bigEndianEquiv (n : Nat) : BitVec n ≃ (Fin n → Bool) :=
  (bitEquiv n).trans (reverseEquiv n)

theorem bigEndianEquiv_symm (n : Nat) (bits : Fin n → Bool) :
    (bigEndianEquiv n).symm bits = BitVec.ofFnBE bits := rfl

theorem uniformBits_law (m : Nat) :
    (Program.uniform (2^m) (Nat.two_pow_pos m)).law.map
      (BitVec.equivFin.symm.toEquiv.trans (bitEquiv m)) = (bitProgram m).law := by
  ext bits
  rw [PairwiseGenerator.map_equiv_apply, Program.law_uniform, uniformLaw_apply, bit_mass,
    Nat.cast_pow, ENNReal.inv_pow]
  simp only [Nat.cast_ofNat]

theorem coordinate_law {n : Nat} (i : Fin n) :
    (bitProgram n).law.map (fun bits => bits i) = Program.coin.law := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (measurable_pi_apply i), bitProgram, Program.law_iid_toMeasure]
  exact (measurePreserving_eval (fun _ : Fin n => Program.coin.law.toMeasure) i).map_eq

def ticketBE {n : Nat} (m : Nat) (hm : m ≤ n*64) (source : EntropyVector.Words n) : Fin (2^m) :=
  (BitVec.ofFnBE (takeBits m hm source)).toFin

theorem ticketBE_law {n : Nat} (m : Nat) (hm : m ≤ n*64) :
    (EntropyVector.seedProgram n).law.map (ticketBE m hm) =
      (Program.uniform (2^m) (Nat.two_pow_pos m)).law := by
  have h := congrArg (fun law : PMF (Fin m → Bool) => law.map
    (fun bits => (BitVec.ofFnBE bits).toFin)) (takeBits_law m hm)
  simp only [PMF.map_comp, Function.comp_def] at h
  rw [show ticketBE m hm = fun source => (BitVec.ofFnBE (takeBits m hm source)).toFin from rfl, h]
  let encoding : (Fin m → Bool) ≃ Fin (2^m) := (bigEndianEquiv m).symm.trans BitVec.equivFin.toEquiv
  change (bitProgram m).law.map encoding = _
  ext code
  rw [PairwiseGenerator.map_equiv_apply, bit_mass, Program.law_uniform, uniformLaw_apply,
    Nat.cast_pow, ENNReal.inv_pow]
  simp only [Nat.cast_ofNat]

def number {n : Nat} (bits : Fin n → Bool) : Nat := (BitVec.ofFnBE bits).toNat

theorem number_lt {n : Nat} (bits : Fin n → Bool) : number bits < 2^n := (BitVec.ofFnBE bits).isLt

theorem ofFnBE_cons {n : Nat} (bit : Bool) (bits : Fin n → Bool) :
    BitVec.ofFnBE (Fin.cons bit bits) = BitVec.cons bit (BitVec.ofFnBE bits) := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  cases i with
  | zero => simp [BitVec.getMsbD_ofFnBE]
  | succ i =>
      have hit : i < n := by omega
      simp only [BitVec.getMsbD_ofFnBE, hi, hit, ↓reduceDIte, BitVec.getMsbD_cons_succ]
      rfl

theorem number_cons {n : Nat} (bit : Bool) (bits : Fin n → Bool) :
    number (Fin.cons bit bits) = bit.toNat*2^n+number bits := by
  rw [number, ofFnBE_cons, BitVec.toNat_cons', Nat.shiftLeft_eq]
  rfl

theorem number_zero (bits : Fin 0 → Bool) : number bits = 0 := by
  simp [number]

theorem number_false (n : Nat) : number (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => exact number_zero _
  | succ n ih =>
    have h : (fun _ : Fin (n+1) => false) = Fin.cons false (fun _ : Fin n => false) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [h,number_cons,ih]
    simp only [Bool.toNat_false,Nat.zero_mul,Nat.zero_add]

end Stochastic.EntropyBits
