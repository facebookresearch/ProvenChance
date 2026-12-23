-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.WordCircuit.Sequence
public import Stochastic.Randomness.WordCircuit.Oracle
@[expose] public section

namespace Stochastic.WordCircuit

theorem Sequence.compile_queries {W R : Nat} (sequence : Sequence W R) (next : Code W R) :
    WordOracle.queries (sequence.compile next) = sequence.queries + WordOracle.queries next := by
  induction sequence with
  | nil => simp [Sequence.compile, Sequence.queries]
  | cons instruction tail ih =>
      rcases instruction with ⟨destination, operation⟩
      cases operation <;> simp [Sequence.compile, WordOracle.queries, Sequence.queries, ih, Nat.add_assoc]

end Stochastic.WordCircuit
