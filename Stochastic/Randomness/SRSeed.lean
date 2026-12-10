-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryGenerator
public import Mathlib.Algebra.GroupWithZero.Units.Equiv

@[expose] public section

set_option maxRecDepth 4096

/-! One complete 64-bit word seeds a pairwise-uniform binary-field stream.
Nonzero, public coordinate scalings preserve every two-coordinate uniform law.
Within each block, the third word is the XOR of the first two. This relation
is used to analyze fixed-input stochastic rounding, not as fresh entropy. -/

namespace Stochastic.SRSeed

open MeasureTheory ProbabilityTheory BinaryField
open scoped BigOperators

def scale (point : Fin BinaryGenerator.cardinal) : Word :=
  if point.val%4 = 0 then 3#32 else if point.val%4 = 1 then 2#32 else 1#32

def multiplyIndex (point value : Fin BinaryGenerator.cardinal) : Fin BinaryGenerator.cardinal :=
  (multiply (scale point) (BitVec.ofFin value)).toFin

def scaled (coefficients : Fin 2 → Fin BinaryGenerator.cardinal)
    (point : Fin BinaryGenerator.cardinal) : Word :=
  BitVec.ofFin (multiplyIndex point (BinaryGenerator.index coefficients point))

def word (source : EntropyVector.Words 1) (point : Fin BinaryGenerator.cardinal) : Word :=
  scaled (BinaryGenerator.wordEquiv 1 source) point

theorem scale_nonzero (point : Fin BinaryGenerator.cardinal) : encode (scale point) ≠ 0 := by
  unfold scale
  split_ifs
  all_goals
    intro h
    have hw := BinaryField.wordEquiv.injective (h.trans encode_zero.symm)
    norm_num at hw

theorem multiplyIndex_injective (point : Fin BinaryGenerator.cardinal) :
    Function.Injective (multiplyIndex point) := by
  intro a b h
  have hw := congrArg (fun i : Fin BinaryGenerator.cardinal => BitVec.ofFin i) h
  dsimp only [multiplyIndex] at hw
  rw [BitVec.ofFin_toFin,BitVec.ofFin_toFin] at hw
  have he := congrArg encode hw
  rw [encode_multiply,encode_multiply] at he
  have he' := mul_left_cancel₀ (scale_nonzero point) he
  have hw' := BinaryField.wordEquiv.injective he'
  exact congrArg BitVec.toFin hw'

noncomputable def multiplier (point : Fin BinaryGenerator.cardinal) :
    Fin BinaryGenerator.cardinal ≃ Fin BinaryGenerator.cardinal :=
  Equiv.ofBijective (multiplyIndex point)
    ((Fintype.bijective_iff_injective_and_card (multiplyIndex point)).mpr
      ⟨multiplyIndex_injective point,rfl⟩)

theorem multiplier_apply (point value : Fin BinaryGenerator.cardinal) :
    multiplier point value = multiplyIndex point value := by
  rw [multiplier,Equiv.coe_ofBijective]

theorem word_eq_multiplier (source : EntropyVector.Words 1) (point : Fin BinaryGenerator.cardinal) :
    (word source point).toFin = multiplier point (BinaryGenerator.seededIndex source point) := by
  unfold word scaled BinaryGenerator.seededIndex
  exact (multiplier_apply point (BinaryGenerator.index (BinaryGenerator.wordEquiv 1 source) point)).symm

theorem tuple_law {t : Nat} (points : Fin t → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (ht : t ≤ 2) :
    (EntropyVector.seedProgram 1).law.map (fun source i => (word source (points i)).toFin) =
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law := by
  let e := Equiv.piCongrRight (fun i : Fin t => multiplier (points i))
  have h := congrArg (fun mass : PMF (Fin t → Fin BinaryGenerator.cardinal) => mass.map e)
    (BinaryGenerator.tuple_law (n := 1) points distinct ht (by decide))
  have he : (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law.map e =
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law := by
    ext output
    rw [PairwiseGenerator.map_equiv_apply]
    simp only [FinitePolynomial.seed_mass]
  have heval (values : Fin t → Fin BinaryGenerator.cardinal) :
      e values = (fun i => multiplier (points i) (values i)) := rfl
  have hm : (EntropyVector.seedProgram 1).law.map
      (fun source i => multiplier (points i) (BinaryGenerator.seededIndex source (points i))) =
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law := by
    simpa only [PMF.map_comp,Function.comp_def,heval] using h.trans he
  have hf : (fun source i => (word source (points i)).toFin) =
      (fun source i => multiplier (points i) (BinaryGenerator.seededIndex source (points i))) := by
    funext source i
    exact word_eq_multiplier source (points i)
  exact (congrArg (fun f : EntropyVector.Words 1 → Fin t → Fin BinaryGenerator.cardinal =>
    (EntropyVector.seedProgram 1).law.map f) hf).trans hm

def point (block : Fin (2^30)) (position : Fin 4) : Fin BinaryGenerator.cardinal :=
  ⟨4*block.val+position.val,by
    have hb := block.isLt
    have hp := position.isLt
    change block.val < 1073741824 at hb
    change 4*block.val+position.val < 4294967296
    omega⟩

theorem point_injective : Function.Injective (fun pair : Fin (2^30) × Fin 4 => point pair.1 pair.2) := by
  rintro ⟨b,j⟩ ⟨c,k⟩ h
  have hv := congrArg Fin.val h
  change 4*b.val+j.val = 4*c.val+k.val at hv
  have hj := j.isLt
  have hk := k.isLt
  have hb : b.val = c.val := by omega
  have hjk : j.val = k.val := by omega
  exact Prod.ext (Fin.ext hb) (Fin.ext hjk)

theorem point_mod (block : Fin (2^30)) (position : Fin 4) :
    (point block position).val%4 = position.val := by
  have := position.isLt
  change (4*block.val+position.val)%4 = position.val
  omega

theorem scale_zero (block : Fin (2^30)) : scale (point block 0) = 3#32 := by
  simp only [scale,point_mod,Fin.val_zero,↓reduceIte]

theorem scale_one (block : Fin (2^30)) : scale (point block 1) = 2#32 := by
  simp only [scale,point_mod,Fin.val_one,Nat.one_ne_zero,↓reduceIte]

theorem scale_two (block : Fin (2^30)) : scale (point block 2) = 1#32 := by
  simp only [scale,point_mod]
  with_unfolding_all decide

theorem xor_low (b j : Nat) (hj : j < 4) : (4*b) ^^^ j = 4*b+j := by
  have hd := Nat.xor_div_two_pow (a := 4*b) (b := j) (n := 2)
  change ((4*b) ^^^ j)/4 = (4*b)/4 ^^^ j/4 at hd
  rw [show (4*b)/4 = b by omega,show j/4 = 0 by omega,Nat.xor_zero] at hd
  have hm := Nat.xor_mod_two_pow (a := 4*b) (b := j) (n := 2)
  change ((4*b) ^^^ j)%4 = (4*b)%4 ^^^ j%4 at hm
  rw [show (4*b)%4 = 0 by omega,Nat.mod_eq_of_lt hj,Nat.zero_xor] at hm
  omega

theorem point_word (block : Fin (2^30)) (position : Fin 4) :
    BitVec.ofFin (point block position) = BitVec.ofFin (point block 0) ^^^ BitVec.ofNat 32 position.val := by
  simp only [point,BitVec.ofFin_eq_ofNat,Fin.val_zero,Nat.add_zero]
  rw [← BitVec.ofNat_xor,xor_low _ _ position.isLt]

set_option maxHeartbeats 2000000 in
theorem encode_one : encode (1#32) = 1 := by
  rw [encode_linear]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  norm_num [BitVec.getLsbD_ofNat,fieldBit]

theorem encode_three : encode (3#32) = 1+encode (2#32) := by
  rw [show (3#32) = (1#32) ^^^ (2#32) by decide,encode_xor,encode_one]

theorem index_encoding (coefficients : Fin 2 → Fin BinaryGenerator.cardinal) (site : Fin BinaryGenerator.cardinal) :
    encode (BitVec.ofFin (BinaryGenerator.index coefficients site)) =
      encode (BitVec.ofFin (coefficients 0)) + encode (BitVec.ofFin (coefficients 1))*encode (BitVec.ofFin site) := by
  rw [BinaryGenerator.index,BitVec.ofFin_toFin]
  simpa only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using
    BinaryGenerator.evaluate_encoding (fun i : Fin 2 => BitVec.ofFin (coefficients i)) (BitVec.ofFin site)

theorem affine_relation (c0 c1 x a : Element) :
    c0+c1*(x+a) = (1+a)*(c0+c1*x)+a*(c0+c1*(x+1)) := by
  calc
    c0+c1*(x+a) = (c0+c1*x)+a*c1 := by ring
    _ = (c0+c1*x)+(a*(c0+c1*x)+a*(c0+c1*x))+a*c1 := by
      rw [CharTwo.add_self_eq_zero]
      ring
    _ = (1+a)*(c0+c1*x)+a*(c0+c1*(x+1)) := by ring

theorem scaled_block_relation (coefficients : Fin 2 → Fin BinaryGenerator.cardinal) (block : Fin (2^30)) :
    scaled coefficients (point block 2) = scaled coefficients (point block 0) ^^^ scaled coefficients (point block 1) := by
  apply BinaryField.wordEquiv.injective
  change encode (scaled coefficients (point block 2)) = encode (scaled coefficients (point block 0) ^^^ scaled coefficients (point block 1))
  simp only [scaled,multiplyIndex,BitVec.ofFin_toFin,encode_xor,encode_multiply,scale_zero,scale_one,scale_two,encode_one,one_mul,
    encode_three,index_encoding]
  rw [point_word block 2,point_word block 1]
  simp only [show BitVec.ofNat 32 (2 : Fin 4).val = 2#32 from rfl,
    show BitVec.ofNat 32 (1 : Fin 4).val = 1#32 from rfl,encode_xor,encode_one]
  exact affine_relation _ _ _ _

theorem block_relation (source : EntropyVector.Words 1) (block : Fin (2^30)) :
    word source (point block 2) = word source (point block 0) ^^^ word source (point block 1) := by
  unfold word
  exact scaled_block_relation _ block

theorem xor_parity (a b : Word) :
    (a ^^^ b).toNat%2 = (a.toNat%2+b.toNat%2)%2 := by
  rw [BitVec.toNat_xor]
  have h := Nat.xor_mod_two_pow (a := a.toNat) (b := b.toNat) (n := 1)
  change (a.toNat ^^^ b.toNat)%2 = a.toNat%2 ^^^ b.toNat%2 at h
  rw [h]
  have ha := Nat.mod_lt a.toNat (by decide : 0 < 2)
  have hb := Nat.mod_lt b.toNat (by decide : 0 < 2)
  by_cases ha0 : a.toNat%2 = 0 <;> by_cases hb0 : b.toNat%2 = 0
  all_goals
    have ha1 : a.toNat%2 = 0 ∨ a.toNat%2 = 1 := by omega
    have hb1 : b.toNat%2 = 0 ∨ b.toNat%2 = 1 := by omega
    rcases ha1 with ha1 | ha1 <;> rcases hb1 with hb1 | hb1 <;> simp_all

theorem block_parity (source : EntropyVector.Words 1) (block : Fin (2^30)) :
    (word source (point block 2)).toNat%2 =
      ((word source (point block 0)).toNat%2+(word source (point block 1)).toNat%2)%2 := by
  rw [block_relation,xor_parity]

end Stochastic.SRSeed
