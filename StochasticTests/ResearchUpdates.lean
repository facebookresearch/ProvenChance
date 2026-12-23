-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.ChaCha20.OSSource
public import Stochastic.Optimization.BFloat16.Computational
public import Stochastic.Watermark.Polynomial.Erasure.FixedKey
public import Stochastic.MCMC.CFTP.Monotone.CycleHeatBath
@[expose] public section

namespace StochasticTests.ResearchUpdates
open Stochastic

def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def chachaReaders : IO Unit := do
  let trace ← IO.mkRef ([] : List Nat)
  let key : EntropyVector.Words 4 := fun _ => 0
  let reader := fun count : USize => do
    trace.modify (· ++ [count.toNat])
    return EntropyVector.encode key
  let _ ← ChaCha20.fromSource reader 0
  ensure ((← trace.get).isEmpty) "zero ChaCha output consumed entropy"
  let actual ← ChaCha20.fromSource reader 17
  let expected := ChaCha20.words key 17 (by decide)
  ensure ((List.finRange 17).all (fun i => actual i == expected i) && (← trace.get) == [32])
    "ChaCha reader lost key bits, changed expansion or repeated a key read"
  trace.set []
  let capped ← try
    let _ ← ChaCha20.fromSource reader 4097
    pure false
    catch _ => pure true
  ensure (capped && (← trace.get).isEmpty) "oversized ChaCha output reached entropy"
  for bytes in [31, 33] do
    trace.set []
    let rejected ← try
      let _ ← ChaCha20.fromSource (fun count => do
        trace.modify (· ++ [count.toNat])
        return ⟨Array.replicate bytes (0 : UInt8)⟩) 1
      pure false
      catch _ => pure true
    ensure (rejected && (← trace.get) == [32]) "malformed ChaCha key used a fallback"
  IO.println "research-updates ChaCha checked readers: zero, exact, cap, short and long"

/-- The reference performs the fused rational update and explicit halfway
rounding. It does not reuse the native integer recurrence. -/
def referenceStep (state : BFloat16Quadratic.State) (ticket : Fin 4) : ℚ :=
  let x : ℚ := (128 + state.val) / 128
  let datum : ℚ := if ticket.val % 2 = 0 then 1 else 3 / 2
  let scaled : ℚ := 128 * ((x + datum) / 2)
  let below : Nat := (scaled.num / scaled.den).toNat
  let above := if scaled = below then 0 else ticket.val / 2
  (below + above : ℚ) / 128

def bfloat16 : IO Unit := do
  for state in List.finRange 65 do
    for ticket in List.finRange 4 do
      let actual := BFloat16Quadratic.step state ticket
      let decoded := FloatLib.Floats.Formats.BinaryInterchange.Model.toRat?
        (BFloat16Quadratic.model actual)
      ensure (decoded == some (referenceStep state ticket))
        "native bfloat16 step differs from rational fused-update rounding"
  let key : EntropyVector.Words 4 := fun i => UInt64.ofNat (i.val + 1)
  let trace ← IO.mkRef ([] : List Nat)
  let reader := fun count : USize => do
    trace.modify (· ++ [count.toNat])
    return EntropyVector.encode key
  let initial : BFloat16Quadratic.State := ⟨32, by decide⟩
  let unchanged ← BFloat16Quadratic.chachaRunBitsFromSource reader 0 initial
  ensure (unchanged == BFloat16Quadratic.bits initial && (← trace.get).isEmpty)
    "zero-step bfloat16 read a key or changed its stored state"
  let actual ← BFloat16Quadratic.chachaRunBitsFromSource reader 17 initial
  let expected := BFloat16Quadratic.wordRunBits 17 initial (ChaCha20.words key 17 (by decide))
  ensure (actual == expected && (← trace.get) == [32])
    "native seeded bfloat16 does not use the declared checked ChaCha expansion"
  IO.println "research-updates bfloat16: 260 rational format references and two seeded executions"

def watermarkErasures : IO Unit := do
  let original : List UInt32 := [1, 2, 3]
  let edited : List UInt32 := [1, 99, 2, 3]
  let registry ← match WatermarkRegistry.prepare (WatermarkDetector.contexts 0 original) with
    | none => throw (IO.userError "research watermark registry rejected")
    | some value => pure value
  let key : EntropyVector.Words 4 := fun i => UInt64.ofNat (i.val + 42)
  let trace ← IO.mkRef ([] : List Nat)
  let reader := fun count : USize => do
    trace.modify (· ++ [count.toNat])
    return EntropyVector.encode key
  let baseline := WatermarkPolynomial.evaluateTokens registry 0 original 4 4 key
  let actual ← WatermarkPolynomial.Erasure.tokensFromSource registry 0 edited 4 4 reader
  match actual with
  | none => throw (IO.userError "edited text was rejected instead of scored")
  | some report =>
    ensure (report.pvalue.map Float.toBits == baseline.map Float.toBits &&
      report.registeredCount == 3 && report.distinctCount == 3 && report.erasedCount == 1 &&
      (← trace.get) == [32]) "erasure scoring, counts or key consumption differ"
  for text in [[], [99, 100]] do
    trace.set []
    let absent ← WatermarkPolynomial.Erasure.tokensFromSource registry 0 text 4 4 reader
    match absent with
    | none => throw (IO.userError "no-evidence text did not return a report")
    | some report =>
      ensure (report.pvalue.isNone && report.registeredCount == 0 && report.distinctCount == 0 &&
        report.erasedCount == text.length && (← trace.get).isEmpty)
        "no-evidence text was detected or reached the key reader"
  IO.println "research-updates watermark: partial registry, erased text and empty no-evidence text"

/-- At the first available DDG depth for uniform 30*n categories, the binary
prefix naming category 30*site+29 selects that site's forcing ticket. These
independently generated fixtures force one complete backward sweep. -/
def cycle (n : Nat) (positive : 0 < n) (raw : Array Nat)
    (expectedReads expectedOffset : Nat) : IO Unit := do
  let cursor ← IO.mkRef (0 : Nat)
  let trace ← IO.mkRef ([] : List Nat)
  let reader := fun count : USize => do
    trace.modify (· ++ [count.toNat])
    let index ← cursor.get
    if valid : index < raw.size then
      cursor.set (index + 1)
      let word : EntropyVector.Words 1 := fun _ => UInt64.ofNat raw[index]
      return EntropyVector.encode word
    else throw (IO.userError "research cycle fixture exhausted")
  let (state, buffer) ← CFTP.Monotone.CycleHeatBath.fromSourceUnbounded positive reader
  ensure ((List.finRange n).all (fun site => !(state site)) &&
    buffer.requests == expectedReads && buffer.offset.val == expectedOffset &&
    (← trace.get) == List.replicate expectedReads 8)
    "monotone heat-bath sweep changed output, bit position or checked reader requests"

def monotoneCycles : IO Unit := do
  cycle 6 (by decide) #[226129736293560] 1 48
  cycle 64 (by decide) #[3770795885910754752, 7576520383381573987, 1584417766752276686,
    5884838394464647350, 6011792209726520051, 3492530374138968839, 11093827301624061635,
    3970716224398128589, 4505639732237957552, 17644447968592341462, 18370428121913364270] 11 64
  IO.println "research-updates monotone CFTP: 6-site and 64-site interacting cycles with exact source positions"

def run : IO Unit := do
  chachaReaders
  (← IO.getStdout).flush
  bfloat16
  (← IO.getStdout).flush
  watermarkErasures
  (← IO.getStdout).flush
  monotoneCycles
  (← IO.getStdout).flush
  IO.println "research-updates native protocol and semantic references passed"

end StochasticTests.ResearchUpdates
