-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.FreshRounding.WordSource
@[expose] public section

namespace StochasticTests.FreshPrecision
open Stochastic
open FloatLib.Floats.Formats.BinaryInterchange

def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

structure Fixture where
  input : ℚ
  lowerBits : Nat
  upperBits : Nat
  numerator : Nat
  denominator : Nat

/-- Endpoint bits and interpolation fractions are specified independently
of FloatLib's alignment, threshold and endpoint-generation functions. -/
def fixtures : Array Fixture := #[
  ⟨1+1/2^53, 0x3ff0000000000000, 0x3ff0000000000001, 1, 2⟩,
  ⟨-(1+1/2^53), 0xbff0000000000000, 0xbff0000000000001, 1, 2⟩,
  ⟨1/(3*2^1074), 0, 1, 1, 3⟩,
  ⟨-1/(3*2^1074), 0x8000000000000000, 0x8000000000000001, 1, 3⟩,
  ⟨1, 0x3ff0000000000000, 0x3ff0000000000000, 0, 1⟩,
  ⟨0, 0, 0, 0, 1⟩,
  ⟨((2^53-1 : Nat) : ℚ)/2^1075, 0x000fffffffffffff, 0x0010000000000000, 1, 2⟩,
  ⟨-((2^53-1 : Nat) : ℚ)/2^1075, 0x800fffffffffffff, 0x8010000000000000, 1, 2⟩]

def decoded (bits : Nat) : IO ℚ :=
  match Numeric.rationalValue (Float.ofBits (UInt64.ofNat bits)) with
  | some value => pure value
  | none => throw (IO.userError "Nonfinite independent endpoint fixture")

def referenceDrift (item : Fixture) (r : Nat) : IO ℚ := do
  let lower ← decoded item.lowerBits
  let upper ← decoded item.upperBits
  let count := item.numerator*2^r/item.denominator
  return ((count : ℚ)/(2^r : Nat)-(item.numerator : ℚ)/item.denominator)*(upper-lower)

def referenceRun (r n initial : Nat) (source : Fin n → UInt64) :
    IO (FreshRounding.Result Nat) := do
  let first ← match fixtures[0]? with
    | some item => pure item
    | none => throw (IO.userError "Empty independent fixture table")
  let mut state := initial
  let mut total : ℚ := 0
  let mut bias : ℚ := 0
  for i in List.finRange n do
    let item := (fixtures[state]?).getD first
    let count := item.numerator*2^r/item.denominator
    let ticket := (source i).toNat % 2^r
    let bits := if 2^r-count ≤ ticket then item.upperBits else item.lowerBits
    total := total + (← decoded bits) - item.input
    bias := bias + (← referenceDrift item r)
    state := (state+1+bits%2)%fixtures.size
  return ⟨state, total, bias⟩

def run : IO Unit := do
  let mut cells : Array (SRCell.Cell FloatFormat.binary64) := #[]
  let mut endpointCount := 0
  for item in fixtures do
    let cell ← match SRCell.checked FloatFormat.binary64 item.input with
      | some cell => pure cell
      | none => throw (IO.userError "Accepted finite fixture was rejected by FloatLib")
    cells := cells.push cell
    let lower ← decoded item.lowerBits
    let upper ← decoded item.upperBits
    for r in [0, 1, 2, 8, 16, 32, 53, 64] do
      let cardinal := 2^r
      let count := item.numerator*cardinal/item.denominator
      let cut := cardinal-count
      let bias ← referenceDrift item r
      ensure (cell.cutBits r == cut &&
        cell.roundProbabilityBits r == (count : ℚ)/cardinal && cell.driftBits r == bias)
        s!"Finite-bit probability/threshold/drift mismatch at width {r}"
      for raw in [0, cardinal-1, cut-1, cut, cut+1] do
        let word : Fin (2^r) := ⟨raw%cardinal, Nat.mod_lt _ (by positivity)⟩
        let bits := if cut ≤ word.val then item.upperBits else item.lowerBits
        let expected := if cut ≤ word.val then upper else lower
        ensure ((cell.runtimeBits r word).toBits.toNat == bits &&
          cell.valueBits r word == expected &&
          Numeric.rationalValue (cell.runtimeBits r word) == some expected)
          s!"Native rounding differs from independent endpoint bits at width {r}"
        endpointCount := endpointCount+1
      if width : r ≤ 64 then
        for raw in [0, 1, 2^32, 0x123456789abcdef, 2^64-1] do
          let word := UInt64.ofNat raw
          ensure ((FreshRounding.wordTicket r width word).val == raw % 2^r)
            s!"One-word ticket differs from integer low-bit reference at width {r}"
      else throw (IO.userError "Invalid bit-width fixture")
    for raw in [0, 2^31, 2^32-1] do
      let word : Fin BinaryGenerator.cardinal :=
        ⟨raw % BinaryGenerator.cardinal, Nat.mod_lt _ (by decide)⟩
      ensure ((cell.runtimeBits 32 word).toBits == (cell.runtime word).toBits &&
        cell.valueBits 32 word == cell.value word && cell.driftBits 32 == cell.drift)
        "The existing 32-bit rounding specialization changed"
  for input in [(10^400 : ℚ), -(10^400 : ℚ)] do
    ensure ((SRCell.checked FloatFormat.binary64 input).isNone)
      "Nonfinite rounding input was silently admitted"
  let first ← match cells[0]? with
    | some cell => pure cell
    | none => throw (IO.userError "Empty checked rounding-cell table")
  let plan : FreshRounding.Plan Nat :=
    { cell := fun state => (cells[state]?).getD first,
      update := fun state value => (state+1+value.toBits.toNat%2)%fixtures.size }
  let mut adaptiveCount := 0
  for r in [0, 1, 2, 8, 16, 32, 53, 64] do
    if width : r ≤ 64 then
      for n in [0, 1, 2, 3, 8, 17] do
        let source : Fin n → UInt64 := fun i => UInt64.ofNat
          ((i.val+1)*0x9e3779b9 + if i.val%2=0 then 1 else 2^64-5)
        for initial in [0, 1, 3] do
          let actual := plan.runWords r width n initial source
          let expected ← referenceRun r n initial source
          ensure (actual.state == expected.state && actual.total == expected.total &&
            actual.bias == expected.bias)
            s!"Adaptive word-driven rounding differs from integer/bit reference at {r}/{n}/{initial}"
          adaptiveCount := adaptiveCount+1
    else throw (IO.userError "Invalid adaptive bit-width fixture")
  ensure (endpointCount == 320 && adaptiveCount == 144) "Native rounding fixture coverage differs"
  IO.println s!"fresh-precision: {endpointCount} endpoint and {adaptiveCount} adaptive references"

end StochasticTests.FreshPrecision
