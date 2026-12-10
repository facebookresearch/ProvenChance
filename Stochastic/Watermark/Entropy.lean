-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Calibration
public import Stochastic.Randomness.EntropyVector
@[expose] public section

namespace Stochastic.WatermarkEntropy
open MeasureTheory
open scoped ENNReal BigOperators

abbrev Words (n : Nat) := Fin n → WatermarkScore.Word
abbrev Bytes (n : Nat) := Fin (n*4) → Fin 256

def oneWordEquiv : (Fin 4 → Fin 256) ≃ WatermarkScore.Word :=
  Entropy.radixEquiv 256 4 (2^32) (by decide)

def wordEquiv (n : Nat) : Bytes n ≃ Words n where
  toFun bytes i := oneWordEquiv (fun j => bytes (finProdFinEquiv (i,j)))
  invFun words position :=
    let pair := finProdFinEquiv.symm position
    oneWordEquiv.symm (words pair.1) pair.2
  left_inv bytes := by
    funext position
    simp only [Equiv.symm_apply_apply]
    exact congrArg bytes (finProdFinEquiv.apply_symm_apply position)
  right_inv words := by
    funext i
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def encode {n : Nat} (words : Words n) : ByteArray :=
  ByteArray.mk (Array.ofFn (fun position => UInt8.ofFin ((wordEquiv n).symm words position)))

@[simp] theorem encode_size {n : Nat} (words : Words n) : (encode words).size = n*4 := by
  simp only [encode,ByteArray.size,Array.size_ofFn]

def decode (n : Nat) (bytes : ByteArray) : Except String (Words n) :=
  if h : bytes.size = n*4 then
    .ok (wordEquiv n (fun i => (bytes.get i.val (by rw [h]; exact i.isLt)).toFin))
  else .error s!"watermark source must return exactly {n*4} bytes"

@[simp] theorem decode_encode {n : Nat} (words : Words n) : decode n (encode words) = .ok words := by
  unfold decode
  rw [dite_eq_left (encode_size words)]
  congr 1
  rw [← (wordEquiv n).apply_symm_apply words]
  apply congrArg (wordEquiv n)
  funext i
  simp only [encode,ByteArray.get,Array.getElem_ofFn,UInt8.ofFin,UInt8.toFin,Equiv.symm_apply_apply]

theorem encode_decode {n : Nat} (bytes : ByteArray) (words : Words n)
    (h : decode n bytes = .ok words) : encode words = bytes := by
  unfold decode at h
  split at h
  · rename_i hs
    have hw := Except.ok.inj h
    rw [← hw]
    unfold encode
    simp only [Equiv.symm_apply_apply]
    cases bytes with
    | mk data =>
        apply congrArg ByteArray.mk
        apply Array.ext
        · simpa only [Array.size_ofFn,ByteArray.size] using hs.symm
        · intro i hi hj
          simp only [Array.getElem_ofFn,ByteArray.get]
          cases data[i]
          rfl
  · contradiction

def byteProgram (n : Nat) : Program (Bytes n) := Program.iid (n*4) (Program.uniform 256 (by decide))
def wordProgram (n : Nat) : Program (Words n) := Program.iid n (Program.uniform (2^32) (by decide))

theorem byte_mass (n : Nat) (bytes : Bytes n) :
    (byteProgram n).law bytes = ((2^32 : ENNReal)⁻¹)^n := by
  simp only [byteProgram,Program.law_iid_apply,Program.law_uniform,uniformLaw_apply,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  rw [Nat.mul_comm n 4,pow_mul,← ENNReal.inv_pow]
  have he : (256 : ENNReal)^4 = 2^32 := by norm_num
  rw [he]

theorem word_mass (n : Nat) (words : Words n) :
    (wordProgram n).law words = ((2^32 : ENNReal)⁻¹)^n := by
  simp only [wordProgram,Program.law_iid_apply,Program.law_uniform,uniformLaw_apply,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

theorem uniform_word_law (n : Nat) : (byteProgram n).law.map (wordEquiv n) = (wordProgram n).law := by
  ext words
  rw [PairwiseGenerator.map_equiv_apply,byte_mass,word_mass]

def fromSource (readBytes : USize → IO ByteArray) (n : Nat) : IO (Words n) := do
  if n > 4096 then throw (IO.userError "watermark source request exceeds 4096 words")
  let bytes ← readBytes (USize.ofNat (n*4))
  match decode n bytes with
  | .ok words => return words
  | .error reason => throw (IO.userError reason)

def fromSystem (n : Nat) : IO (Words n) := fromSource IO.getRandomBytes n

end Stochastic.WatermarkEntropy
