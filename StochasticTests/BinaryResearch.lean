-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryGenerator

@[expose] public section

namespace StochasticTests.BinaryResearch

open Stochastic BinaryField

example : BinaryField.multiply (0x80000000#32) (2#32) = 0x00400007#32 := by decide

example : BinaryField.multiply (0xffffffff#32) (0xffffffff#32) = 2866106366#32 := by decide

example : BinaryField.multiply (0x12345678#32) (0xabcdef01#32) = 2627676991#32 := by decide

/-- These words expose digits excluded by the prime-field codec. The binary
family uses them without rejection, including the last counter in its horizon. -/
def boundaryWords : EntropyVector.Words 2 := fun i =>
  if i.val = 0 then 5697289922173604375 else 6204490082765445028

example : ((BinaryGenerator.wordEquiv 2 boundaryWords) 0).val = 4294967295 := by decide
example : ((BinaryGenerator.wordEquiv 2 boundaryWords) 1).val = 4294967294 := by decide
example : ((BinaryGenerator.wordEquiv 2 boundaryWords) 2).val = 4294967295 := by decide
example : ((BinaryGenerator.wordEquiv 2 boundaryWords) 3).val = 0 := by decide

set_option maxRecDepth 8192 in
example : (BinaryGenerator.seededIndex boundaryWords ⟨4294967295, by decide⟩).val =
    13419860 := by decide

example (points : Fin 4 → Fin BinaryGenerator.cardinal) (h : Function.Injective points) :
    (EntropyVector.seedProgram 2).law.map (fun source i => BinaryGenerator.seededIndex source (points i)) =
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive 4).law :=
  BinaryGenerator.tuple_law points h (by decide) (by decide)

end StochasticTests.BinaryResearch
