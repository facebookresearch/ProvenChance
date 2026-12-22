-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.ChaCha20.Specification
@[expose] public section

namespace Stochastic.ChaCha20

/-- Each counter block is evaluated once. At most eight output words share
one block, and no counter is converted after the type-enforced bound. -/
def expandCached (key : Key) (nonce : Nonce) (n : Nat)
    (fits : (n + 7) / 8 ≤ 2^32) : Vector UInt64 n :=
  let count := (n + 7) / 8
  let blocks : Vector State count := Vector.ofFn fun i =>
    let counter : Fin (2^32) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt fits⟩
    block key nonce (UInt32.ofNat counter.val)
  Vector.ofFn fun i =>
    word blocks[i.val / 8] ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩

/-- Caching preserves every output bit of the simple expansion specification. -/
theorem expandCached_eq (key : Key) (nonce : Nonce) (n : Nat)
    (fits : (n + 7) / 8 ≤ 2^32) :
    expandCached key nonce n fits = expand key nonce n fits := by
  apply Vector.ext
  intro i hi
  simp only [expandCached, expand, Vector.getElem_ofFn]

end Stochastic.ChaCha20
