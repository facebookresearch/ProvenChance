-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.Layout
public import Stochastic.Runtime
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord

/-- The runtime SplitMix output permutation, including the initial advance,
compiled entirely to the closed word instruction set. -/
def mixCode {N : Nat} (i : Fin N) : Sequence N (registerCount N) :=
  [(scratch (N := N) 4, .input i),
   (scratch (N := N) 1, .constant 0x9e3779b97f4a7c15),
   (scratch (N := N) 4, .add (scratch (N := N) 4) (scratch (N := N) 1)),
   (scratch (N := N) 10, .constant 30),
   (scratch (N := N) 5, .shiftRight (scratch (N := N) 4) (scratch (N := N) 10)),
   (scratch (N := N) 4, .xor (scratch (N := N) 4) (scratch (N := N) 5)),
   (scratch (N := N) 1, .constant 0xbf58476d1ce4e5b9),
   (scratch (N := N) 4, .mul (scratch (N := N) 4) (scratch (N := N) 1)),
   (scratch (N := N) 10, .constant 27),
   (scratch (N := N) 5, .shiftRight (scratch (N := N) 4) (scratch (N := N) 10)),
   (scratch (N := N) 4, .xor (scratch (N := N) 4) (scratch (N := N) 5)),
   (scratch (N := N) 1, .constant 0x94d049bb133111eb),
   (scratch (N := N) 4, .mul (scratch (N := N) 4) (scratch (N := N) 1)),
   (scratch (N := N) 10, .constant 31),
   (scratch (N := N) 5, .shiftRight (scratch (N := N) 4) (scratch (N := N) 10)),
   (scratch (N := N) 4, .xor (scratch (N := N) 4) (scratch (N := N) 5))]

theorem mixCode_output {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) :
    (Sequence.execute source (mixCode i) registers)[scratch (N := N) 4] =
      Generator.mix (source i + 0x9e3779b97f4a7c15) := by
  simp [mixCode, Sequence.execute, Operation.eval, Fin.getElem_fin, Generator.mix]

theorem mixCode_preserves {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (j : Fin (registerCount N))
    (coefficient : j ≠ scratch (N := N) 1) (mixed : j ≠ scratch (N := N) 4)
    (temporary : j ≠ scratch (N := N) 5) (shift : j ≠ scratch (N := N) 10) :
    (Sequence.execute source (mixCode i) registers)[j] = registers[j] := by
  simp only [mixCode, Sequence.execute, Fin.getElem_fin, Vector.getElem_set, Fin.val_inj,
    Ne.symm coefficient, Ne.symm mixed, Ne.symm temporary, Ne.symm shift, ↓reduceIte]

theorem mixCode_work {N : Nat} (i : Fin N) :
    Sequence.work (mixCode i) = 16 * registerCount N + 51 := by
  simp only [mixCode, Sequence.work, Operation.work]
  omega

theorem mixCode_queries {N : Nat} (i : Fin N) : Sequence.queries (mixCode i) = 1 := by
  simp only [mixCode, Sequence.queries]

end Stochastic.Freivalds.Circuit
