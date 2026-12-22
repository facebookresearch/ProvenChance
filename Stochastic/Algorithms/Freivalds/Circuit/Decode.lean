-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Decoder
public import Stochastic.Algorithms.Freivalds.Circuit.Mix
public import Stochastic.Algorithms.Freivalds.Circuit.Admit
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord
open scoped Classical

theorem radix_toNat : (UInt64.ofNat Seed64.digitSize).toNat = Seed64.digitSize := rfl

theorem admissible_mixed_iff (word : UInt64) : admissible word ↔
    mixedWord word / UInt64.ofNat Seed64.digitSize < UInt64.ofNat Seed64.prime ∧
    mixedWord word % UInt64.ofNat Seed64.digitSize < UInt64.ofNat Seed64.prime := by
  simp only [admissible, digit_first, digit_second, UInt64.lt_iff_toNat_lt,
    UInt64.toNat_div, UInt64.toNat_mod, prime_toNat, radix_toNat]

def decodeCode {N : Nat} (i : Fin N) : Sequence N (registerCount N) :=
  mixCode i ++ admitCode i

theorem decodeCode_digit {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N))
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime)
    (radix : registers[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize) :
    (Sequence.execute source (decodeCode i) registers)[bank 0 i] = encode (decodedVector source i) := by
  let next := Sequence.execute source (mixCode i) registers
  have nextModulus : next[scratch (N := N) 8] = UInt64.ofNat Seed64.prime :=
    (mixCode_preserves i source registers (scratch (N := N) 8)
      (by simp) (by simp) (by simp) (by simp)).trans modulus
  have nextRadix : next[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize :=
    (mixCode_preserves i source registers (scratch (N := N) 9)
      (by simp) (by simp) (by simp) (by simp)).trans radix
  have stored : next[scratch (N := N) 4] = mixedWord (source i) := mixCode_output i source registers
  rw [decodeCode, Sequence.execute_append, admitCode_digit i source next _ stored nextModulus nextRadix]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_mod, UInt64.toNat_div, prime_toNat, radix_toNat,
    decodedVector, encode_toNat, ZMod.val_natCast, digit_first]

theorem decodeCode_flag {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (flag : UInt64)
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime)
    (radix : registers[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize)
    (previous : registers[scratch (N := N) 6] = flag) :
    (Sequence.execute source (decodeCode i) registers)[scratch (N := N) 6] =
      if admissible (source i) then flag else 0 := by
  let next := Sequence.execute source (mixCode i) registers
  have nextModulus : next[scratch (N := N) 8] = UInt64.ofNat Seed64.prime :=
    (mixCode_preserves i source registers (scratch (N := N) 8)
      (by simp) (by simp) (by simp) (by simp)).trans modulus
  have nextRadix : next[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize :=
    (mixCode_preserves i source registers (scratch (N := N) 9)
      (by simp) (by simp) (by simp) (by simp)).trans radix
  have nextPrevious : next[scratch (N := N) 6] = flag :=
    (mixCode_preserves i source registers (scratch (N := N) 6)
      (by simp) (by simp) (by simp) (by simp)).trans previous
  have stored : next[scratch (N := N) 4] = mixedWord (source i) := mixCode_output i source registers
  rw [decodeCode, Sequence.execute_append,
    admitCode_flag i source next _ flag stored nextModulus nextRadix nextPrevious]
  by_cases low : mixedWord (source i) % UInt64.ofNat Seed64.digitSize < UInt64.ofNat Seed64.prime <;>
    by_cases high : mixedWord (source i) / UInt64.ofNat Seed64.digitSize < UInt64.ofNat Seed64.prime <;>
    simp [admissible_mixed_iff, low, high]

theorem decodeCode_preserves {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (j : Fin (registerCount N))
    (digit : j ≠ bank 0 i) (coefficient : j ≠ scratch (N := N) 1)
    (mixed : j ≠ scratch (N := N) 4) (temporary : j ≠ scratch (N := N) 5)
    (flag : j ≠ scratch (N := N) 6) (comparison : j ≠ scratch (N := N) 7)
    (shift : j ≠ scratch (N := N) 10) :
    (Sequence.execute source (decodeCode i) registers)[j] = registers[j] := by
  rw [decodeCode, Sequence.execute_append,
    admitCode_preserves i source _ j digit temporary comparison flag,
    mixCode_preserves i source registers j coefficient mixed temporary shift]

theorem decodeCode_work {N : Nat} (i : Fin N) :
    Sequence.work (decodeCode i) = 23*registerCount N + 79 := by
  simp only [decodeCode, Sequence.work_append, mixCode_work, admitCode_work]
  omega

theorem decodeCode_queries {N : Nat} (i : Fin N) : Sequence.queries (decodeCode i) = 1 := by
  simp only [decodeCode, Sequence.queries_append, mixCode_queries, admitCode_queries, Nat.add_zero]

end Stochastic.Freivalds.Circuit
