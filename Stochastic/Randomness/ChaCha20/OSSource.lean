-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.ChaCha20.Source
@[expose] public section

namespace Stochastic.ChaCha20

/-- On macOS and Linux, request a fresh key from the operating-system random
device. The checked reader rejects a short request; source errors propagate.
The physical key's security remains an external source assumption. -/
def fromOS (n : Nat) : IO (EntropyVector.Words n) :=
  fromSource (fun count => IO.FS.withFile "/dev/urandom" .read (fun handle => handle.read count)) n

/-- A zero-length computation does not open the random device. -/
theorem fromReader_zero {M : Type → Type} [Monad M]
    (reader : USize → M ByteArray) (reject : {α : Type} → String → M α) :
    fromReader 0 reader reject = pure (fun i => Fin.elim0 i) := by
  rw [fromReader, dite_eq_left rfl]
  congr 1

/-- The exact same expansion is used by the pure byte reader and native IO.
The existing codec checks all 256 key bits before expansion. -/
theorem fromReader_encoded (n : Nat) (positive : n ≠ 0)
    (supported : n ≤ EntropyVector.maxWords) (seed : EntropyVector.Words 4) :
    fromReader (M := Except String) n (fun _ => .ok (EntropyVector.encode seed))
      (fun reason => .error reason) =
        .ok (words seed n (by unfold EntropyVector.maxWords at supported; omega)) := by
  simp only [fromReader, positive, ↓reduceDIte, supported,
    EntropyVector.fromReader_const 4 (by decide), EntropyVector.decode_encode]
  rfl

end Stochastic.ChaCha20
