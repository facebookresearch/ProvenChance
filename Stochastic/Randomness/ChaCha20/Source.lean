-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.ChaCha20.Expansion
public import Stochastic.Randomness.ComputationalSource
@[expose] public section

namespace Stochastic.ChaCha20

/-- Split the complete 256-bit word seed into eight little-endian RFC words. -/
def keyOfWords (seed : EntropyVector.Words 4) : Key :=
  Vector.ofFn fun i =>
    (seed ⟨i.val / 2, by omega⟩ >>> UInt64.ofNat (32 * (i.val % 2))).toUInt32

def words (seed : EntropyVector.Words 4) (n : Nat)
    (fits : (n + 7) / 8 ≤ 2^32) : EntropyVector.Words n :=
  fun i => (expandCached (keyOfWords seed) #v[0, 0, 0] n fits)[i]

/-- The real PRG experiment samples one ideal 256-bit key. This definition
does not assert that an operating-system key has this physical law. -/
noncomputable def law (n : Nat) (fits : (n + 7) / 8 ≤ 2^32) :
    PMF (EntropyVector.Words n) := (EntropyVector.seedProgram 4).law.map (fun seed => words seed n fits)

/-- A named, bounded computational assumption for this concrete generator.
It compares only the explicitly costed word programs, not all measurable sets. -/
def Secure (n : Nat) (fits : (n + 7) / 8 ≤ 2^32) (time : Nat) (advantage : ℝ) : Prop :=
  ComputationalSource.Close (law n fits) (EntropyVector.seedProgram n).law time advantage

theorem algorithm_bound {W R : Nat} {α : Type*} (fits : (W + 7) / 8 ≤ 2^32)
    (algorithm : EntropyVector.Words W → α) (failure : α → Bool)
    (code : WordCircuit.Code W R)
    (implementation : code.run = fun source => failure (algorithm source))
    (time : Nat) (advantage bound : ℝ) (secure : Secure W fits time advantage)
    (cost : code.cost ≤ time)
    (ideal_bound : (((EntropyVector.seedProgram W).law.map
      (fun source => failure (algorithm source))) true).toReal ≤ bound) :
    (((law W fits).map (fun source => failure (algorithm source))) true).toReal ≤
      bound + advantage :=
  ComputationalSource.reference_transfer (law W fits) algorithm failure code implementation
    time advantage bound secure cost ideal_bound

/-- Request exactly 32 key bytes through the existing checked byte codec.
The output cap is checked before calling the reader; zero output is entropy-free. -/
def fromReader {M : Type → Type} [Monad M] (n : Nat) (readBytes : USize → M ByteArray)
    (reject : {α : Type} → String → M α) : M (EntropyVector.Words n) := do
  if hzero : n = 0 then return fun i => Fin.elim0 (Fin.cast hzero i)
  if supported : n ≤ EntropyVector.maxWords then
    let seed ← EntropyVector.fromReader 4 readBytes reject
    return words seed n (by unfold EntropyVector.maxWords at supported; omega)
  else reject "ChaCha20 expansion exceeds 4096 words"

def fromSource (readBytes : USize → IO ByteArray) (n : Nat) : IO (EntropyVector.Words n) :=
  fromReader n readBytes (fun reason => throw (IO.userError reason))

end Stochastic.ChaCha20
