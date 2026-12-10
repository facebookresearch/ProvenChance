-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import StochasticTests.GaussianNative
public section
set_option exponentiation.threshold 4096

namespace Stochastic.GaussianSourceTests

private def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def checkSource (words : EntropyVector.Words 4) (bits : UInt64) : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let value ← GaussianQuantile.sampleFromSource (fun requested => do
    ensure (requested.toNat == 32) "Gaussian source did not request exactly 32 bytes"
    calls.modify (·+1)
    return EntropyVector.encode words)
  ensure ((← calls.get) == 1) "Gaussian source repeated or omitted its byte request"
  ensure (value.toBits == bits && value.isFinite) "Gaussian byte-source replay changed its IEEE output"

def checkIO : IO Unit := do
  checkSource (fun _ => 0) 0
  let some reference := GaussianNativeReference.references.find? (fun item => item.ticket == 2^254)
    | throw (IO.userError "Gaussian quarter-ticket reference is missing")
  let some bits := reference.bits
    | throw (IO.userError "Gaussian quarter-ticket reference is not accepted")
  checkSource reference.words bits
  for size in [31,33] do
    let calls ← IO.mkRef (0 : Nat)
    let rejected ← try
      let _ ← GaussianQuantile.sampleFromSource (fun requested => do
        ensure (requested.toNat == 32) "Gaussian malformed reader was requested with a wrong size"
        calls.modify (·+1)
        return ByteArray.mk (Array.replicate size 0))
      pure false
    catch reason =>
      pure (reason.toString == "seed entropy source must return exactly 32 bytes")
    ensure rejected s!"Gaussian source accepted or misdiagnosed {size} bytes"
    ensure ((← calls.get) == 1) "Gaussian malformed source repeated or omitted its read"
  let propagated ← try
    let _ ← GaussianQuantile.sampleFromSource (fun _ => throw (IO.userError "gaussian injected reader failure"))
    pure false
  catch reason =>
    pure (reason.toString == "gaussian injected reader failure")
  ensure propagated "Gaussian source swallowed a reader failure"
  IO.println "  PASS Gaussian source: 32-byte request, one read, exact replay, short/long rejection, reader failure"

def run : IO Unit := do
  GaussianNativeReference.run
  checkIO

end Stochastic.GaussianSourceTests
