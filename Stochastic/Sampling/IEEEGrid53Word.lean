-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEGrid53

@[expose] public section

/-! The native upper-53-bit binary64 sampler and its exact uniform grid law. -/

namespace Stochastic.IEEEGrid53

open Numeric.IEEEUnit
open scoped ENNReal

def highSelect : Fin 53 ↪ Fin (1*64) where
  toFun i := ⟨i.val+11,by have h := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    dsimp only at he
    omega

def highTicket (source : EntropyVector.Words 1) : Fin (2^53) :=
  (BitVec.ofFnLE (fun i => EntropyBits.vectorEquiv 1 source (highSelect i))).toFin

def sample (source : EntropyVector.Words 1) : Float :=
  native (code (ticketEquiv (highTicket source)))

theorem highTicket_law : (EntropyVector.seedProgram 1).law.map highTicket =
    (Program.uniform (2^53) (Nat.two_pow_pos 53)).law := by
  have h := congrArg (fun law : PMF (Fin 53 → Bool) => law.map
    (fun bits => (BitVec.ofFnLE bits).toFin)) (EntropyBits.selected_law highSelect)
  simp only [PMF.map_comp,Function.comp_def] at h
  change (EntropyVector.seedProgram 1).law.map highTicket = _ at h
  rw [h]
  let encoding : (Fin 53 → Bool) ≃ Fin (2^53) :=
    (EntropyBits.bitEquiv 53).symm.trans BitVec.equivFin.toEquiv
  change (EntropyBits.bitProgram 53).law.map encoding = _
  ext value
  rw [PairwiseGenerator.map_equiv_apply,EntropyBits.bit_mass,Program.law_uniform,
    uniformLaw_apply,Nat.cast_pow,ENNReal.inv_pow]
  simp only [Nat.cast_ofNat]

theorem sample_law : (EntropyVector.seedProgram 1).law.map sample = floatProgram.law := by
  have h := congrArg (fun law : PMF (Fin (2^53)) =>
    law.map (fun ticket => native (code (ticketEquiv ticket)))) highTicket_law
  simp only [PMF.map_comp,Function.comp_def] at h
  unfold floatProgram program
  rw [Program.law_map,Program.law_map,PMF.map_comp]
  change (EntropyVector.seedProgram 1).law.map
    (fun source => native (code (ticketEquiv (highTicket source)))) = _
  exact h

theorem sample_value (source : EntropyVector.Words 1) :
    Numeric.IEEE.observed (sample source) = ((highTicket source).val : ℚ)/2^53 :=
  native_point_value _

theorem sample_finite (source : EntropyVector.Words 1) : (sample source).isFinite = true :=
  finite _

theorem sample_bits (source : EntropyVector.Words 1) :
    (sample source).toBits = UInt64.ofNat (code (ticketEquiv (highTicket source))).val := native_bits _

def highBits (bits : Fin 64 → Bool) : Fin 53 → Bool :=
  fun i => bits ⟨i.val+11,by have h := i.isLt; omega⟩

theorem highBits_bitvec (bits : Fin 64 → Bool) :
    BitVec.ofFnLE (highBits bits) = ((BitVec.ofFnLE bits) >>> 11).setWidth 53 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbound : 11+i < 64 := by omega
  simp only [BitVec.getLsbD_ofFnLE,hi,hbound,↓reduceDIte,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,decide_true,Bool.true_and,highBits]
  congr 1
  apply Fin.ext
  dsimp only
  omega

theorem highBits_value (bits : Fin 64 → Bool) :
    (BitVec.ofFnLE (highBits bits)).toNat = (BitVec.ofFnLE bits).toNat/2^11 := by
  rw [highBits_bitvec,BitVec.toNat_setWidth]
  have h := BitVec.toNat_ushiftRight_lt (BitVec.ofFnLE bits) 11 (by decide)
  change (BitVec.ofFnLE bits >>> 11).toNat < 2^53 at h
  rw [Nat.mod_eq_of_lt h,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem highSelect_pair (i : Fin 53) : highSelect i =
    finProdFinEquiv ((0 : Fin 1),⟨i.val+11,by have h := i.isLt; omega⟩) := by
  apply Fin.ext
  rfl

theorem highTicket_bits (source : EntropyVector.Words 1) : highTicket source =
    (BitVec.ofFnLE (highBits (EntropyBits.wordEquiv (source 0)))).toFin := by
  have hb : (fun i : Fin 53 => EntropyBits.vectorEquiv 1 source (highSelect i)) =
      highBits (EntropyBits.wordEquiv (source 0)) := by
    funext i
    change EntropyBits.wordEquiv
      (source (finProdFinEquiv.symm (highSelect i)).1)
      (finProdFinEquiv.symm (highSelect i)).2 = _
    rw [highSelect_pair,Equiv.symm_apply_apply]
    rfl
  exact congrArg (fun bits : Fin 53 → Bool => (BitVec.ofFnLE bits).toFin) hb

theorem ofFnLE_word (word : UInt64) : BitVec.ofFnLE (EntropyBits.wordEquiv word) = word.toBitVec := by
  change (EntropyBits.bitEquiv 64).symm
    ((EntropyBits.bitEquiv 64) word.toBitVec) = word.toBitVec
  exact (EntropyBits.bitEquiv 64).symm_apply_apply word.toBitVec

theorem highTicket_value (source : EntropyVector.Words 1) :
    (highTicket source).val = (source 0).toNat/2^11 := by
  rw [highTicket_bits]
  change (BitVec.ofFnLE (highBits (EntropyBits.wordEquiv (source 0)))).toNat = _
  rw [highBits_value,ofFnLE_word]
  rfl

def wordTicket (source : EntropyVector.Words 1) : Fin (2^53) :=
  ⟨(source 0).toNat/2^11,by
    have h := (highTicket source).isLt
    rw [highTicket_value] at h
    exact h⟩

theorem wordTicket_eq (source : EntropyVector.Words 1) : wordTicket source = highTicket source := by
  apply Fin.ext
  exact (highTicket_value source).symm

def nativeWord (source : EntropyVector.Words 1) : Float :=
  native (code (ticketEquiv (wordTicket source)))

theorem nativeWord_eq_sample (source : EntropyVector.Words 1) : nativeWord source = sample source := by
  unfold nativeWord sample
  rw [wordTicket_eq]

theorem nativeWord_law : (EntropyVector.seedProgram 1).law.map nativeWord = floatProgram.law := by
  rw [show nativeWord = sample from funext nativeWord_eq_sample]
  exact sample_law

theorem nativeWord_value (source : EntropyVector.Words 1) :
    Numeric.IEEE.observed (nativeWord source) =
      (((source 0).toNat/2^11 : Nat) : ℚ)/2^53 := by
  rw [nativeWord_eq_sample,sample_value,highTicket_value]

end Stochastic.IEEEGrid53
