-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Robust.TokenCodec
public import Stochastic.Watermark.Polynomial.Erasure.EProcess
public import Stochastic.MCMC.CFTP.Monotone.CycleHeatBath.Hamiltonian
public import Stochastic.Optimization.BFloat16.PRF
@[expose] public section

namespace StochasticTests.ResearchFrontier
open Stochastic

def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

/-- Integer polynomial convolution followed by high-degree reduction. This
reference does not use the native field's xtime/multiply implementation. -/
def referenceMultiply (x y : Nat) : Nat := Id.run do
  let mut product := 0
  for degree in List.range 32 do
    if (y / 2^degree) % 2 = 1 then product := Nat.xor product (x * 2^degree)
  for offset in (List.range 32).reverse do
    if (product / 2^(offset+32)) % 2 = 1 then
      product := Nat.xor product ((2^32 + 0x400007) * 2^offset)
  return product

def referenceCoefficients (key : EntropyVector.Words 8) : Array Nat :=
  ((List.finRange 8).flatMap fun i =>
    let z := (key i).toNat + 0x9e3779b97f4a7c15
    let z := z % 2^64
    let z := (Nat.xor z (z / 2^30) * 0xbf58476d1ce4e5b9) % 2^64
    let z := (Nat.xor z (z / 2^27) * 0x94d049bb133111eb) % 2^64
    let z := Nat.xor z (z / 2^31)
    [z / 2^32, z % 2^32]).toArray

def referencePolynomial (coefficients : Array Nat) (point : Nat) : Nat :=
  coefficients.toList.reverse.foldl (fun accumulator coefficient =>
    Nat.xor coefficient (referenceMultiply point accumulator)) 0

def referenceWriter (coefficients : Array Nat) (N : Nat) : List UInt32 :=
  (List.range N).map fun position =>
    let selected := ((List.range 8).find? (fun candidate =>
      (referencePolynomial coefficients (8*position+candidate)) % 2 == 1)).getD 0
    UInt32.ofNat (8*position+selected)

def referenceScore (coefficients : Array Nat) (tokens : List UInt32) : Nat :=
  ((tokens.filter (fun token => token.toNat < 32000)).dedup.map fun token =>
    (referencePolynomial coefficients token.toNat) % 2).sum

def robustWatermark : IO Unit := do
  let key : EntropyVector.Words 8 := fun i => UInt64.ofNat (0x123456789abcdef + 777*i.val)
  let coefficients := referenceCoefficients key
  let expected := referenceWriter coefficients 4000
  let actual := WatermarkRobust.writeTokens (N := 4000) (by decide) key
  ensure (actual == expected) "robust writer differs from integer polynomial/selection reference"
  let missing : UInt32 := 4294967295
  let variants := [actual, actual.drop 96, List.replicate 96 missing ++ actual.drop 96,
    actual ++ List.replicate 96 missing, actual.take 96 ++ actual]
  for text in variants do
    let result ← match WatermarkRobust.evaluateTokens 4000 text key with
      | none => throw (IO.userError "valid edited watermark text rejected")
      | some value => pure value
    let expectedScore := referenceScore coefficients text
    ensure (result.score == (expectedScore : ℚ) &&
      WatermarkRobust.rejects (1/2048) (some result))
      "edited watermark score/reference or actual rational rejection differs"
  for text in [[], [missing, missing]] do
    let result := WatermarkRobust.evaluateTokens 4000 text key
    ensure (result.isSome && (result.bind (·.pvalue)).isNone &&
      !(WatermarkRobust.rejects (1/2048) result)) "no-evidence text produced a rejection"
  ensure ((WatermarkRobust.evaluateTokens 4000 (actual ++ List.replicate 97 missing) key).isNone)
    "oversized robust text bypassed the pre-key limit"
  let calls ← IO.mkRef ([] : List Nat)
  let reader := fun count : USize => do
    calls.modify (· ++ [count.toNat])
    return EntropyVector.encode key
  let output ← WatermarkRobust.writeTokensFromSource 4000 reader
  ensure (output == some actual && (← calls.get) == [64]) "robust writer changed key bytes or read count"
  for N in [0, 4097] do
    calls.set []
    let output ← WatermarkRobust.writeTokensFromSource N reader
    ensure (output.isNone && (← calls.get).isEmpty) "invalid writer profile reached entropy"
  for size in [63, 65] do
    calls.set []
    let rejected ← try
      let _ ← WatermarkRobust.writeTokensFromSource 1 (fun count => do
        calls.modify (· ++ [count.toNat])
        return ⟨Array.replicate size (0 : UInt8)⟩)
      pure false
      catch _ => pure true
    ensure (rejected && (← calls.get) == [64]) "malformed robust writer key used a fallback"
  IO.println "research-frontier robust watermark: 4000 integer-reference tokens, five edit variants, strict readers"

def anytimeWatermark : IO Unit := do
  let withValue (value : Float) : Option WatermarkPolynomial.Erasure.Report :=
    some ⟨some value, 1, 1, 0⟩
  let eighth := Float.ofBits 0x3fc0000000000000
  ensure (WatermarkPolynomial.Erasure.Anytime.rejects (1/8) (withValue eighth) &&
    !(WatermarkPolynomial.Erasure.Anytime.rejects ((1/8 : ℚ)-1/2^1000) (withValue eighth)))
    "anytime comparison rounded the rational level"
  ensure (!(WatermarkPolynomial.Erasure.Anytime.rejects (1/(2^1075 : ℚ))
    (withValue (Float.ofBits 1)))) "subnormal p-value crossed an underflowed rational level"
  for value in [Float.ofBits 0x7ff0000000000000, Float.ofBits 0x7ff8000000000001] do
    ensure (!(WatermarkPolynomial.Erasure.Anytime.rejects 1 (withValue value)))
      "nonfinite anytime p-value produced an alarm"
  let text := (List.range 512).map UInt32.ofNat
  let registry ← match WatermarkRegistry.prepare (WatermarkDetector.contexts 0 text) with
    | none => throw (IO.userError "anytime registry rejected")
    | some registry => pure registry
  let key : EntropyVector.Words 1 := fun _ => 6204490082765445028
  let initial := WatermarkPolynomial.Erasure.Anytime.initial (1/2) key
  let invalid := initial.step registry 0 (List.replicate 4097 (0 : UInt32)) 1
  let absent := invalid.step registry 0 [65535] 1
  let detected := absent.step registry 0 text 1
  ensure (invalid.next == 1 && invalid.lastReport.isNone && !invalid.alarm && invalid.capital == 0 &&
    absent.next == 2 && (absent.lastReport.bind (·.pvalue)).isNone && absent.capital == 0 &&
    detected.next == 3 && detected.alarm && detected.capital == 2 && detected.key 0 == key 0)
    "anytime budget, no-evidence behavior, shared key or exact e-value capital differs"
  ensure ((WatermarkPolynomial.Erasure.Anytime.start 0 key).isNone &&
    (WatermarkPolynomial.Erasure.Anytime.start 2 key).isNone &&
    (WatermarkPolynomial.Erasure.Anytime.start (1/2) key).isSome)
    "invalid anytime level admitted"
  IO.println "research-frontier anytime: exact rational/subnormal boundaries, invalid inspections, shared key and capital"

def spinBit (mask site : Nat) : Bool := (mask / 2^site) % 2 == 1

def referenceWeight (n mask : Nat) : Nat :=
  2^((List.range n).countP (fun site => spinBit mask site == spinBit mask ((site+1)%n)))

def maskOf {n : Nat} (state : CFTP.Monotone.Configuration n) : Nat :=
  ((List.finRange n).map (fun site => if state site then 2^site.val else 0)).sum

/-- Enumerating at most 64 states is confined to this independent reference.
The production CFTP runner continues to use its packed endpoint arrays. -/
def gibbsCycle (n : Nat) (positive : 0 < n) : IO Unit := do
  let size := 2^n
  let mut rows : Array (Array Nat) := #[]
  for mask in List.range size do
    let mut row := Array.replicate size 0
    for site in List.finRange n do
      for ticket in List.finRange 30 do
        let target := maskOf (CFTP.Monotone.CycleHeatBath.update positive site ticket
          (fun coordinate => spinBit mask coordinate.val))
        if valid : target < row.size then row := row.set target (row[target] + 1)
        else throw (IO.userError "heat-bath update escaped its bit configuration")
    ensure (row.toList.sum == n*30) "heat-bath transition row is not stochastic"
    rows := rows.push row
  let weights := (List.range size).map (referenceWeight n)
  ensure (weights.sum == 3^n + 1) "independent cyclic Gibbs partition differs"
  for left in List.range size do
    for right in List.range size do
      ensure (referenceWeight n left * ((rows[left]!)[right]!) ==
        referenceWeight n right * ((rows[right]!)[left]!)) "native heat-bath detailed balance differs"
  for right in List.range size do
    let incoming := ((List.range size).map fun left =>
      referenceWeight n left * ((rows[left]!)[right]!)).sum
    ensure (incoming == referenceWeight n right * n*30) "native Gibbs incoming law differs"

/-- Compare the actual expanded source and its compiled block-oracle failure
test, including empty input and both sides of block boundaries. Security is
not inferred from these deterministic execution checks. -/
def computationalBridge : IO Unit := do
  let key : EntropyVector.Words 4 := fun i => UInt64.ofNat (0x987654321 + 1337*i.val)
  for n in [0, 1, 7, 8, 9, 17, 65] do
    if bound : n ≤ 4096 then
      have horizon : n ≤ WordOracle.domain := by
        change n ≤ 34359738368
        omega
      have fits : (n+7)/8 ≤ 2^32 := by
        change (n+7)/8 ≤ 4294967296
        omega
      let source := ChaCha20.words key n fits
      for i in List.finRange n do
        let address := Fin.castLE horizon i
        ensure (ChaCha20.WordPRF.family key address == source i &&
          ChaCha20.BlockPRF.flatten (ChaCha20.BlockPRF.family key) address == source i)
          "block-oracle lane differs from the actual ChaCha expansion"
      for initialValue in [0, 32, 64] do
        if valid : initialValue < 65 then
          let initial : BFloat16Quadratic.State := ⟨initialValue, valid⟩
          for threshold in [1, 17, 32] do
            if validThreshold : threshold < 33 then
              let m : Fin 33 := ⟨threshold, validThreshold⟩
              let code := BFloat16Quadratic.Circuit.compile n initial m
              let oracleCode := WordOracle.compile horizon code
              let result := BFloat16Quadratic.Circuit.failure m
                (BFloat16Quadratic.wordRun n initial source)
              ensure (code.run source == result &&
                oracleCode.run (ChaCha20.BlockPRF.flatten (ChaCha20.BlockPRF.family key)) == result &&
                WordOracle.cost oracleCode == 126*n+118 && WordOracle.queries oracleCode == n)
                "bfloat16 PRF failure compiler or exact oracle budget differs"
            else throw (IO.userError "invalid bridge threshold fixture")
        else throw (IO.userError "invalid bridge state fixture")
    else throw (IO.userError "invalid bridge horizon fixture")
  IO.println "research-frontier PRF: 63 complete failure compilers, exact block queries and charged work"

def run : IO Unit := do
  anytimeWatermark
  (← IO.getStdout).flush
  robustWatermark
  (← IO.getStdout).flush
  computationalBridge
  (← IO.getStdout).flush
  for n in [3, 4, 5, 6] do
    if positive : 0 < n then gibbsCycle n positive
    else throw (IO.userError "invalid Gibbs reference size")
  IO.println "research-frontier Gibbs: full transition rows, detailed balance and partition at 3–6 sites"

end StochasticTests.ResearchFrontier
