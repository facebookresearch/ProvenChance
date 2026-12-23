-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Robust.Power
@[expose] public section

namespace Stochastic.WatermarkRobust

def tokenWord (token : Token) : UInt32 := UInt32.ofNat token.val

theorem tokenWord_decoded (token : Token) : (tokenWord token).toFin = token := by
  apply Fin.ext
  change token.val % 2^32 = token.val
  exact Nat.mod_eq_of_lt token.isLt

def writeTokens {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) : List UInt32 := (write horizon key).map tokenWord

theorem writeTokens_decoded {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) : (writeTokens horizon key).map UInt32.toFin = write horizon key := by
  simp only [writeTokens, List.map_map]
  have identity : UInt32.toFin ∘ tokenWord = id := by
    funext token
    exact tokenWord_decoded token
  rw [identity, List.map_id]

theorem tokens_false_positive (N : Nat) (tokens : List UInt32)
    (alpha : ℚ) (nonnegative : 0 ≤ alpha) (upper : alpha ≤ 1) :
    (EntropyVector.seedProgram 8).law.toMeasure.real
      {key | rejects alpha (evaluateTokens N tokens key) = true} ≤ (alpha : ℝ) :=
  false_positive N (tokens.map UInt32.toFin) alpha nonnegative upper

/-- The bounded-edit power theorem applies to the actual UInt32 writer and
detector. Token conversion preserves every insertion/deletion/substitution
alignment and every stored identifier. -/
theorem tokens_edited_failure_probability
    (editor : EntropyVector.Words 8 → List UInt32)
    (budget : ∀ key, ∃ cost ≤ 96, WatermarkEdits.Alignment
      (writeTokens (N := 4000) (by decide) key) (editor key) cost) :
    (EntropyVector.seedProgram 8).law.toMeasure.real
      {key | rejects (1/2048) (evaluateTokens 4000 (editor key) key) = false} ≤ 1/8192 := by
  apply edited_failure_probability (fun key => (editor key).map UInt32.toFin)
  intro key
  obtain ⟨cost, bound, alignment⟩ := budget key
  exact ⟨cost, bound, by simpa only [writeTokens_decoded] using alignment.map UInt32.toFin⟩

/-- Input limits are checked before requesting the single 64-byte key.
Malformed reads and reader errors use EntropyVector's strict failure path. -/
def writeTokensFromReader {M : Type → Type} [Monad M] (N : Nat)
    (reader : USize → M ByteArray) (reject : String → M (EntropyVector.Words 8)) :
    M (Option (List UInt32)) := do
  if valid : 0 < N ∧ N ≤ 4096 then
    let key ← EntropyVector.fromReader 8 reader reject
    return some (writeTokens (N := N) (by
      have bound := valid.2
      change N*8 ≤ 4294967296
      omega) key)
  else return none

/-- The IO entry point uses the same checked reader and pure polynomial writer. -/
def writeTokensFromSource (N : Nat) (reader : USize → IO ByteArray) : IO (Option (List UInt32)) :=
  writeTokensFromReader N reader (fun reason => throw (IO.userError reason))

/-- Complete constant-byte reader correspondence, including malformed reads.
This is the executable codec law, not a premise about a physical source. -/
theorem writeTokensFromReader_const (N : Nat) (bytes : ByteArray) :
    writeTokensFromReader (M := Except String) N (fun _ => .ok bytes) Except.error =
      if valid : 0 < N ∧ N ≤ 4096 then
        (EntropyVector.decode 8 bytes).map (fun key => some (writeTokens (N := N) (by
          have _bound := valid.2
          change N*8 ≤ 4294967296
          omega) key))
      else .ok none := by
  by_cases valid : 0 < N ∧ N ≤ 4096
  · simp only [writeTokensFromReader, valid,
      EntropyVector.fromReader_const 8 (by decide)]
    cases EntropyVector.decode 8 bytes <;> rfl
  · simp only [writeTokensFromReader, valid, ↓reduceDIte]
    rfl

/-- Invalid input does not evaluate the reader or the rejection continuation. -/
theorem writeTokensFromReader_invalid {M : Type → Type} [Monad M] (N : Nat)
    (reader : USize → M ByteArray) (reject : String → M (EntropyVector.Words 8))
    (invalid : ¬ (0 < N ∧ N ≤ 4096)) :
    writeTokensFromReader N reader reject = pure none := by
  simp only [writeTokensFromReader, invalid, ↓reduceDIte]

end Stochastic.WatermarkRobust
