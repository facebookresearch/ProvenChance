-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Entropy

@[expose] public section

/-!
# Joint entropy seeds, including 128 and 256 bits

Words are decoded little endian in chronological order. One complete byte
vector is the source of a seed vector: the API neither expands a shorter seed
nor treats individual uniform byte marginals as joint uniformity.
-/

namespace Stochastic.EntropyVector

open scoped ENNReal BigOperators

abbrev Words (n : Nat) := Fin n → UInt64
abbrev Bytes (n : Nat) := Fin (n * 8) → Fin 256
abbrev Seed128 := Words 2
abbrev Seed256 := Words 4

/-- The equivalence describes the same little-endian layout as the byte codec. -/
def wordEquiv (n : Nat) : Bytes n ≃ Words n where
  toFun bytes i := Entropy.wordEquiv (fun j => bytes (finProdFinEquiv (i, j)))
  invFun words position :=
    let pair := finProdFinEquiv.symm position
    Entropy.wordEquiv.symm (words pair.1) pair.2
  left_inv bytes := by
    funext position
    simp only [Equiv.symm_apply_apply]
    exact congrArg bytes (finProdFinEquiv.apply_symm_apply position)
  right_inv words := by
    funext i
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

def encode {n : Nat} (words : Words n) : ByteArray :=
  ByteArray.mk (Array.ofFn (fun position => UInt8.ofFin ((wordEquiv n).symm words position)))

@[simp] theorem encode_size {n : Nat} (words : Words n) : (encode words).size = n * 8 := by
  simp only [encode, ByteArray.size, Array.size_ofFn]

def decode (n : Nat) (bytes : ByteArray) : Except String (Words n) :=
  if h : bytes.size = n * 8 then
    .ok (wordEquiv n (fun i => (bytes.get i.val (by rw [h]; exact i.isLt)).toFin))
  else .error s!"seed entropy source must return exactly {n * 8} bytes"

@[simp] theorem decode_encode {n : Nat} (words : Words n) :
    decode n (encode words) = .ok words := by
  unfold decode
  rw [dite_eq_left (encode_size words)]
  congr 1
  rw [← (wordEquiv n).apply_symm_apply words]
  apply congrArg (wordEquiv n)
  funext i
  simp only [encode, ByteArray.get, Array.getElem_ofFn, UInt8.ofFin, UInt8.toFin,
    Equiv.symm_apply_apply]

theorem encode_decode {n : Nat} (bytes : ByteArray) (words : Words n)
    (h : decode n bytes = .ok words) : encode words = bytes := by
  unfold decode at h
  split at h
  · rename_i hs
    have hwords := Except.ok.inj h
    rw [← hwords]
    unfold encode
    simp only [Equiv.symm_apply_apply]
    cases bytes with
    | mk data =>
      apply congrArg ByteArray.mk
      apply Array.ext
      · simpa only [Array.size_ofFn, ByteArray.size] using hs.symm
      · intro i hi hj
        simp only [Array.getElem_ofFn, ByteArray.get]
        cases data[i]
        rfl
  · contradiction

/-- Uniform *joint* byte reference, not an assertion about a physical device. -/
def byteProgram (n : Nat) : Program (Bytes n) :=
  Program.iid (n * 8) (Program.uniform 256 (by decide))

def seedProgram (n : Nat) : Program (Words n) := Program.iid n SplitMix.seedProgram

theorem byte_mass (n : Nat) (bytes : Bytes n) :
    (byteProgram n).law bytes = ((UInt64.size : ENNReal)⁻¹) ^ n := by
  simp only [byteProgram, Program.law_iid_apply, Program.law_uniform, uniformLaw_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← Nat.cast_pow, ← Nat.cast_pow]
  congr 2
  change (256 : Nat) ^ (n * 8) = ((256 : Nat) ^ 8) ^ n
  rw [← pow_mul, Nat.mul_comm]

@[simp] theorem seed_mass (n : Nat) (words : Words n) :
    (seedProgram n).law words = ((UInt64.size : ENNReal)⁻¹) ^ n := by
  simp only [seedProgram, Program.law_iid_apply, SplitMix.seed_mass, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem uniform_seed_law (n : Nat) :
    (byteProgram n).law.map (wordEquiv n) = (seedProgram n).law := by
  ext words
  rw [PairwiseGenerator.map_equiv_apply, byte_mass, seed_mass]

/-- Nonideal joint byte laws transfer through the same verified codec. -/
theorem source_approximation (n : Nat) (source : PMF (Bytes n)) (scale slack : ENNReal)
    (h : LawApproximation source (byteProgram n).law scale slack) :
    LawApproximation (source.map (wordEquiv n)) (seedProgram n).law scale slack := by
  rw [← uniform_seed_law]
  exact h.map (wordEquiv n)

/-- Bound the request before converting its size to the machine-sized IO API. -/
def maxWords : Nat := 4096

def fromReader {M : Type → Type} [Monad M] (n : Nat) (readBytes : USize → M ByteArray)
    (reject : String → M (Words n)) : M (Words n) := do
  if n > maxWords then return ← reject "entropy request exceeds 4096 words"
  let bytes ← readBytes (USize.ofNat (n * 8))
  match decode n bytes with
  | .ok words => return words
  | .error reason => reject reason

/-- Pure and IO readers share this bounded request and complete byte codec. -/
def fromSource (readBytes : USize → IO ByteArray) (n : Nat) : IO (Words n) :=
  fromReader n readBytes (fun reason => throw (IO.userError reason))

theorem fromReader_const (n : Nat) (hn : n ≤ maxWords) (bytes : ByteArray) :
    fromReader (M := Except String) n (fun _ => .ok bytes) Except.error = decode n bytes := by
  simp only [fromReader,not_lt.mpr hn,↓reduceIte]
  change (match decode n bytes with
    | .ok words => Except.ok words
    | .error reason => Except.error reason) = decode n bytes
  cases decode n bytes <;> rfl

def fromSystem (n : Nat) : IO (Words n) := fromSource IO.getRandomBytes n

end Stochastic.EntropyVector
