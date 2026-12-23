-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.Layout
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord

/-- Check both original radix-2^32 digits, retain the high digit for the
matrix test, and propagate rejection without retries or renormalization. -/
def admitCode {N : Nat} (i : Fin N) : Sequence N (registerCount N) :=
  let s := scratch (N := N)
  let output := bank 0 i
  [(s 5, .mod (s 4) (s 9)),
   (s 7, .less (s 5) (s 8)),
   (s 6, .mul (s 6) (s 7)),
   (output, .div (s 4) (s 9)),
   (s 7, .less output (s 8)),
   (s 6, .mul (s 6) (s 7)),
   (output, .mod output (s 8))]

theorem admitCode_digit {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (word : UInt64)
    (stored : registers[scratch (N := N) 4] = word)
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime)
    (radix : registers[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize) :
    (Sequence.execute source (admitCode i) registers)[bank 0 i] =
      (word / UInt64.ofNat Seed64.digitSize) % UInt64.ofNat Seed64.prime := by
  simp only [Fin.getElem_fin] at stored modulus radix
  simp only [admitCode, Sequence.execute, Operation.eval, Fin.getElem_fin,
    Vector.getElem_set, Fin.val_inj, scratch_eq, scratch_ne_bank, bank_ne_scratch,
    ↓reduceIte, stored, modulus, radix]
  simp

theorem admitCode_flag {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (word flag : UInt64)
    (stored : registers[scratch (N := N) 4] = word)
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime)
    (radix : registers[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize)
    (previous : registers[scratch (N := N) 6] = flag) :
    (Sequence.execute source (admitCode i) registers)[scratch (N := N) 6] =
      (flag * (if word % UInt64.ofNat Seed64.digitSize < UInt64.ofNat Seed64.prime then 1 else 0)) *
        (if word / UInt64.ofNat Seed64.digitSize < UInt64.ofNat Seed64.prime then 1 else 0) := by
  simp only [Fin.getElem_fin] at stored modulus radix previous
  simp only [admitCode, Sequence.execute, Operation.eval, Fin.getElem_fin,
    Vector.getElem_set, Fin.val_inj, scratch_eq, scratch_ne_bank, bank_ne_scratch,
    ↓reduceIte, stored, modulus, radix, previous]
  simp

theorem admitCode_preserves {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (j : Fin (registerCount N))
    (digit : j ≠ bank 0 i) (low : j ≠ scratch (N := N) 5)
    (comparison : j ≠ scratch (N := N) 7) (flag : j ≠ scratch (N := N) 6) :
    (Sequence.execute source (admitCode i) registers)[j] = registers[j] := by
  simp only [admitCode, Sequence.execute, Fin.getElem_fin, Vector.getElem_set, Fin.val_inj,
    Ne.symm digit, Ne.symm low, Ne.symm comparison, Ne.symm flag, ↓reduceIte]

theorem admitCode_work {N : Nat} (i : Fin N) :
    Sequence.work (admitCode i) = 7*registerCount N + 28 := by
  simp only [admitCode, Sequence.work, Operation.work]
  omega

theorem admitCode_queries {N : Nat} (i : Fin N) : Sequence.queries (admitCode i) = 0 := by
  simp only [admitCode, Sequence.queries, Nat.zero_add]

end Stochastic.Freivalds.Circuit
