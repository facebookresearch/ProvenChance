-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.ChaCha20.Expansion
@[expose] public section

namespace StochasticTests.ChaCha20

def parseWords (args : List String) : Option (Vector UInt32 12) := do
  let fields ← args.mapM (fun text => do
    let number ← text.toNat?
    if number < UInt32.size then some (UInt32.ofNat number) else none)
  let fields := fields.toArray
  if h : fields.size = 12 then some ⟨fields, h⟩ else none

/-- A native vector interface for comparison with an independent RFC 8439
implementation. Inputs are public test fixtures, never OS-generated keys. -/
def run (args : List String) : IO UInt32 := do
  match args with
  | mode :: fields =>
      match parseWords fields with
      | none => IO.eprintln "expected 12 bounded words"; return 2
      | some input =>
          let key := #v[input[0], input[1], input[2], input[3], input[4], input[5], input[6], input[7]]
          let nonce := #v[input[8], input[9], input[10]]
          if mode = "block" then
            let output := Stochastic.ChaCha20.block key nonce input[11]
            IO.println (String.intercalate "," (output.toArray.toList.map (fun word => toString word.toNat)))
            return 0
          else if mode = "expand" then
            let n := input[11].toNat
            if supported : n ≤ 4096 then
              let output := Stochastic.ChaCha20.expandCached key nonce n (by omega)
              IO.println (String.intercalate "," (output.toArray.toList.map (fun word => toString word.toNat)))
              return 0
            else IO.eprintln "expansion exceeds 4096 words"; return 2
          else IO.eprintln "expected block or expand"; return 2
  | [] => IO.eprintln "expected block or expand"; return 2

end StochasticTests.ChaCha20
