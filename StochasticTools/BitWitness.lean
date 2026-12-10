-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEBitSamplers
public import Stochastic.Sampling.FloatBernoulli
public import Lean.Data.Json

@[expose] public section

/-! Lossless traces of the actual IO buffered interpreter, for independent
finite execution witnesses. The finite reader throws on exhaustion and never
supplies a fallback word. No statement about a physical reader's law is made.
-/

namespace StochasticTools.BitWitness

open Stochastic Lean

def parseWord (value : String) : Except String UInt64 := do
  if value.isEmpty || value.length > 20 then throw "invalid UInt64 word"
  let some n := value.toNat? | throw "invalid UInt64 word"
  if n < 2^64 then return UInt64.ofNat n else throw "UInt64 word is out of range"

def parseWords (value : String) : Except String (Array UInt64) := do
  if value.length > 2048 then throw "word tape is too long"
  let parts := value.splitOn ","
  if parts.length > 64 then throw "at most 64 source words are supported"
  return (← parts.mapM parseWord).toArray

def bufferJson (buffer : BitProgram.Buffer) : Json := Json.mkObj [
  ("word_bits",toJson (toString buffer.word.toNat)),
  ("offset",toJson buffer.offset.val),("requests",toJson buffer.requests)]

def traceProgram {α : Type} {n : Nat} (p : BitProgram α n) (encode : α → Json)
    (algorithm : String) (parameter : String) (words : Array UInt64) : IO Json := do
  if h : n ≤ words.size*64 then
    let source : EntropyVector.Words words.size := fun i => words[i.val]
    let expected := BitProgram.fromWords p h source
    let cursor ← IO.mkRef (0 : Nat)
    let readBytes : USize → IO ByteArray := fun size => do
      if size != 8 then throw (IO.userError "bit interpreter requested an invalid byte count")
      let index ← cursor.get
      if hi : index < words.size then
        cursor.set (index+1)
        return Entropy.encode words[index]
      else throw (IO.userError "word tape exhausted")
    let (output,buffer) ← BitProgram.executeFromSource p readBytes
    let used ← cursor.get
    let requests := (expected.2+63)/64
    let offset := if expected.2 = 0 then 64 else (expected.2-1)%64+1
    let word ← if hrequest : requests = 0 then pure (0 : UInt64) else
      if hread : requests ≤ words.size then
        pure (words[requests-1]'(by omega))
      else throw (IO.userError "bit model exceeded the source word budget")
    let agrees := encode output.1 == encode expected.1 && output.2 == expected.2 &&
      buffer.requests == requests && buffer.offset.val == offset && buffer.word == word && used == requests
    unless agrees do throw (IO.userError "native buffered interpreter disagreed with its bit model")
    return Json.mkObj [
      ("schema_version",toJson (1 : Nat)),("algorithm",toJson algorithm),
      ("rng_protocol",toJson "buffered_fair_bits_v1"),("parameter",toJson parameter),
      ("source_words",toJson (words.map (fun word => toString word.toNat))),
      ("query_budget",toJson n),("query_count",toJson output.2),("consumed_words",toJson used),
      ("output",encode output.1),("buffer",bufferJson buffer),("native_runner_agreement",toJson agrees)]
  else throw (IO.userError "word tape is shorter than the declared bit budget")

def trace (algorithm parameter wordText report : String) : IO Unit := do
  let words ← match parseWords wordText with
    | .ok words => pure words
    | .error error => throw (IO.userError error)
  let result ← match algorithm with
    | "bernoulli" => do
        let word ← match parseWord parameter with
          | .ok word => pure word
          | .error error => throw (IO.userError error)
        let probability := Float.ofBits word
        match FloatBernoulli.ofFloat probability with
        | none => throw (IO.userError "Bernoulli parameter must be a finite Float in [0,1]")
        | some code =>
            traceProgram (BitBernoulli.floatSampler code)
              (fun bit => Json.mkObj [("boolean",toJson bit)]) algorithm parameter words
    | "ieee-prefix" => do
        if parameter != "unit" then throw (IO.userError "IEEE uniform parameter must be unit")
        traceProgram IEEEPrefixProgram.uniform
          (fun value => Json.mkObj [("float_bits",toJson (toString value.toBits.toNat))]) algorithm parameter words
    | "ieee-down" => do
        if parameter != "unit" then throw (IO.userError "IEEE uniform parameter must be unit")
        traceProgram IEEEBitSamplers.down
          (fun value => Json.mkObj [("float_bits",toJson (toString value.toBits.toNat))]) algorithm parameter words
    | "ieee-nearest" => do
        if parameter != "unit" then throw (IO.userError "IEEE uniform parameter must be unit")
        traceProgram IEEEBitSamplers.nearest
          (fun value => Json.mkObj [("float_bits",toJson (toString value.toBits.toNat))]) algorithm parameter words
    | _ => throw (IO.userError "unknown bit-sampling algorithm")
  IO.FS.writeFile report (result.pretty ++ "\n")

end StochasticTools.BitWitness
