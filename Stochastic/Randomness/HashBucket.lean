-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.RademacherFamily
@[expose] public section
namespace Stochastic.HashBucket
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def selectedTicket {m : Nat} (select : Fin m ↪ Fin (1*64))
    (source : EntropyVector.Words 1) : Fin (2^m) :=
  (BitVec.ofFnLE fun i => EntropyBits.vectorEquiv 1 source (select i)).toFin

theorem selectedTicket_law {m : Nat} (select : Fin m ↪ Fin (1*64)) :
    (EntropyVector.seedProgram 1).law.map (selectedTicket select) =
      (Program.uniform (2^m) (Nat.two_pow_pos m)).law := by
  have h := congrArg (fun law : PMF (Fin m → Bool) =>
    law.map (fun bits => (BitVec.ofFnLE bits).toFin)) (EntropyBits.selected_law select)
  simp only [PMF.map_comp,Function.comp_def] at h
  change (EntropyVector.seedProgram 1).law.map (selectedTicket select) = _ at h
  rw [h]
  let encoding : (Fin m → Bool) ≃ Fin (2^m) :=
    (EntropyBits.bitEquiv m).symm.trans BitVec.equivFin.toEquiv
  change (EntropyBits.bitProgram m).law.map encoding = _
  ext value
  rw [PairwiseGenerator.map_equiv_apply,EntropyBits.bit_mass,Program.law_uniform,
    uniformLaw_apply,Nat.cast_pow,ENNReal.inv_pow]
  simp only [Nat.cast_ofNat]

def lowTicket (b : Nat) (index : Fin BinaryGenerator.cardinal) : Fin (2^b) :=
  (BitVec.ofFnLE fun i : Fin b => (BitVec.ofFin index).getLsbD i.val).toFin

theorem lowTicket_selected (b : Nat) (hb : b ≤ 32) (source : EntropyVector.Words 1) :
    lowTicket b (selectedTicket (Fin.castLEEmb (by decide : 32 ≤ 1*64)) source) =
      selectedTicket (Fin.castLEEmb (hb.trans (by decide : 32 ≤ 1*64))) source := by
  apply Fin.ext
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi32 : i < 32 := hi.trans_le hb
  simp only [selectedTicket,BitVec.ofFin_toFin,BitVec.getLsbD_ofFnLE,
    hi,hi32,↓reduceDIte]
  congr 1

theorem lowTicket_law (b : Nat) (hb : b ≤ 32) :
    (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.map (lowTicket b) =
      (Program.uniform (2^b) (Nat.two_pow_pos b)).law := by
  have h := congrArg (fun law : PMF (Fin BinaryGenerator.cardinal) => law.map (lowTicket b))
    (selectedTicket_law (Fin.castLEEmb (by decide : 32 ≤ 1*64)))
  simp only [PMF.map_comp,Function.comp_def] at h
  simp_rw [lowTicket_selected b hb] at h
  rw [selectedTicket_law] at h
  exact h.symm

theorem lowTicket_value (b : Nat) (index : Fin BinaryGenerator.cardinal) :
    (lowTicket b index).val = index.val % 2^b := by
  have hbits : (BitVec.ofFnLE fun i : Fin b => (BitVec.ofFin index).getLsbD i.val) =
      (BitVec.ofFin index).setWidth b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ofFnLE,BitVec.getLsbD_setWidth,hi,↓reduceDIte,
      decide_true,Bool.true_and]
  change (BitVec.ofFnLE fun i : Fin b => (BitVec.ofFin index).getLsbD i.val).toNat = _
  rw [hbits,BitVec.toNat_setWidth]
  rfl

end Stochastic.HashBucket
