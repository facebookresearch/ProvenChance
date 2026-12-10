-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.SplitMix
public import Stochastic.Randomness.Approximation
public import Stochastic.IID
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Stochastic.Entropy

open MeasureTheory
open scoped ENNReal BigOperators

abbrev Bytes := Fin 8 → Fin 256

/-- Keep the radix symbolic while constructing the equivalence, so an
independent kernel need not reduce unknown machine-word division. -/
def radixEquiv (width count size : Nat) (hsize : size = width ^ count) :
    (Fin count → Fin width) ≃ Fin size :=
  finFunctionFinEquiv.trans (finCongr hsize.symm)

/-- Little-endian conversion: coordinate `i` has weight `256^i`. -/
def wordEquiv : Bytes ≃ UInt64 :=
  (radixEquiv 256 8 UInt64.size (by rfl)).trans SplitMix.finEquiv.symm

def encode (seed : UInt64) : ByteArray :=
  ByteArray.mk (Array.ofFn (fun i => UInt8.ofFin (wordEquiv.symm seed i)))

@[simp] theorem encode_size (seed : UInt64) : (encode seed).size = 8 := by
  simp only [encode, ByteArray.size, Array.size_ofFn]

/-- Decode exactly eight bytes. Invalid lengths produce an explicit error;
every indexed read carries a proof that it is in bounds. -/
def decode (bytes : ByteArray) : Except String UInt64 :=
  if h : bytes.size = 8 then
    .ok (wordEquiv (fun i => (bytes.get i.val (by rw [h]; exact i.isLt)).toFin))
  else .error "seed entropy source must return exactly eight bytes"

@[simp] theorem decode_encode (seed : UInt64) : decode (encode seed) = .ok seed := by
  unfold decode
  rw [dite_eq_left (encode_size seed)]
  congr 1
  rw [← wordEquiv.apply_symm_apply seed]
  apply congrArg wordEquiv
  funext i
  simp only [encode, ByteArray.get, Array.getElem_ofFn, UInt8.ofFin, UInt8.toFin,
    Equiv.symm_apply_apply]

theorem decode_wrong_size (bytes : ByteArray) (h : bytes.size ≠ 8) :
    decode bytes = .error "seed entropy source must return exactly eight bytes" := by
  exact dite_eq_right h

private theorem byte_roundtrip (byte : UInt8) : UInt8.ofFin byte.toFin = byte := by
  cases byte
  rfl

/-- Every accepted byte array is reproduced exactly; decoding cannot ignore
bytes, collapse distinct inputs, or accept an undocumented encoding. -/
theorem encode_decode (bytes : ByteArray) (seed : UInt64) (h : decode bytes = .ok seed) :
    encode seed = bytes := by
  unfold decode at h
  split at h
  · rename_i hs
    have hseed := Except.ok.inj h
    rw [← hseed]
    unfold encode
    simp only [Equiv.symm_apply_apply]
    cases bytes with
    | mk data =>
      apply congrArg ByteArray.mk
      apply Array.ext
      · simpa only [Array.size_ofFn, ByteArray.size] using hs.symm
      · intro i hi hj
        simp only [Array.getElem_ofFn, ByteArray.get]
        exact byte_roundtrip _
  · contradiction

/-- Ideal byte law, used only as a mathematical reference. The actual system
entropy operation below is not identified with this law by an axiom. -/
def byteProgram : Program Bytes := Program.iid 8 (Program.uniform 256 (by decide))

theorem byte_mass (bytes : Bytes) :
    byteProgram.law bytes = (UInt64.size : ENNReal)⁻¹ := by
  simp only [byteProgram, Program.law_iid_apply, Program.law_uniform, uniformLaw_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.inv_pow, ← Nat.cast_pow]
  rfl

theorem uniform_seed_law : byteProgram.law.map wordEquiv = SplitMix.seedProgram.law := by
  ext seed
  rw [PairwiseGenerator.map_equiv_apply, byte_mass, SplitMix.seed_mass]

/-- Biased or otherwise imperfect byte-source contracts survive the proved
codec. The result applies to an entire eight-byte vector law, rather than
assuming that uniform byte marginals imply a uniform seed. -/
theorem source_approximation (source : PMF Bytes) (scale slack : ENNReal)
    (h : LawApproximation source byteProgram.law scale slack) :
    LawApproximation (source.map wordEquiv) SplitMix.seedProgram.law scale slack := by
  rw [← uniform_seed_law]
  exact h.map wordEquiv

/-- An injectable byte reader keeps device failures and short reads testable.
The result still carries no claim about the reader's probability law. -/
def fromSource (readBytes : USize → IO ByteArray) : IO UInt64 := do
  let bytes ← readBytes 8
  match decode bytes with
  | .ok seed => return seed
  | .error reason => throw (IO.userError reason)

/-- Read from Lean's system entropy API, reject incorrect lengths, and return
the seed for replay. Distributional and hardware assumptions remain external;
Lean does not promise cryptographic security for `IO.getRandomBytes`. -/
def fromSystem : IO UInt64 := fromSource IO.getRandomBytes

end Stochastic.Entropy
