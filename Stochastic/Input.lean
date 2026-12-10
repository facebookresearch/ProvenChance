-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Mean
public import Lean.Data.Json

@[expose] public section

/-! # Reading decimal observations as exact rationals and floating-point values -/

namespace Stochastic.Input

/-- The exact decimal value and its floating-point interpretation. A decimal
outside the finite Float range retains its exact value; total evaluators return
the rational shadow if native arithmetic has no finite representation. -/
structure Number where
  rational : ℚ
  floating : Float
  deriving Repr

/-- Default limits for the file-based runner. Mathematical algorithms can still
operate on caller-supplied datasets independently of file ingestion. -/
structure Limits where
  maxBytes : Nat := 16 * 1024 * 1024
  maxRows : Nat := 100000
  maxLines : Nat := 200000
  maxLineBytes : Nat := 4096
  deriving Repr

/-- Bound decimal parsing work before the JSON parser constructs powers of ten. -/
def checkDecimalSize (text : String) : Except String Unit := do
  if text.length > 4096 then
    throw "number exceeds the supported maximum of 4096 characters"
  let normalized := text.trimAscii.toString
  match normalized.toList.head? with
  | some first =>
      unless first.isDigit || first == '-' do
        throw "expected a JSON decimal number"
  | none => throw "expected a JSON decimal number"
  let parts := (normalized.splitOn "e").flatMap (fun part => part.splitOn "E")
  if let _ :: exponent :: _ := parts then
    let digits := if exponent.startsWith "-" || exponent.startsWith "+" then
        (exponent.drop 1).toString
      else exponent
    -- Check the leading exponent even when the parser will subsequently reject
    -- an invalid suffix; JSON constructs a number before checking trailing text.
    let exponentDigits := String.ofList (digits.toList.takeWhile Char.isDigit)
    if let some magnitude := exponentDigits.toNat? then
      if magnitude > 1000 then
        throw "scientific exponent exceeds the supported magnitude of 1000"

/-- Parse a bounded JSON decimal number, including scientific notation.
Exact decimals remain valid when their Float interpretation overflows. -/
def parseNumber (text : String) : Except String Number := do
  checkDecimalSize text
  let json ← (Lean.Json.parse text).mapError (fun _ => "expected a JSON decimal number")
  match json with
  | .num value =>
      if value.exponent > 1000 then
        throw "decimal scale exceeds the supported maximum of 1000"
      let floating := if value.mantissa == 0 && text.trimAscii.toString.startsWith "-" then
          -value.toFloat
        else value.toFloat
      let rational := (value.mantissa : ℚ) / (10 ^ value.exponent : ℚ)
      pure ⟨rational, floating⟩
  | _ => throw "expected a JSON decimal number"

namespace Internal

/-- Ingestion keeps one bounded line and the accepted observations, rather
than materializing every line or the complete file. -/
structure ParseState where
  bytes : Nat := 0
  lineNumber : Nat := 1
  line : ByteArray := ByteArray.empty
  rows : Array Number := #[]

def finishLine (state : ParseState) (limits : Limits) : Except String ParseState := do
  if state.lineNumber > limits.maxLines then
    throw s!"dataset exceeds the maximum of {limits.maxLines} raw lines"
  let some text := String.fromUTF8? state.line
    | throw "dataset is not valid UTF-8"
  let trimmed := text.trimAscii.toString
  let rows ← if trimmed.isEmpty || trimmed.startsWith "#" then pure state.rows else do
    if state.rows.size ≥ limits.maxRows then
      throw s!"line {state.lineNumber}: dataset exceeds the maximum of {limits.maxRows} observations"
    let value ← (parseNumber trimmed).mapError
      (fun reason => s!"line {state.lineNumber}: {reason}")
    pure (state.rows.push value)
  pure { state with lineNumber := state.lineNumber+1, line := ByteArray.empty, rows := rows }

def consumeBytes (chunk : ByteArray) (limits : Limits) :
    (remaining offset : Nat) → offset+remaining ≤ chunk.size → ParseState → Except String ParseState
  | 0, _offset, _bound, state => pure state
  | remaining+1, offset, bound, state => do
    if state.bytes ≥ limits.maxBytes then
      throw s!"dataset exceeds the maximum of {limits.maxBytes} bytes"
    let byte := chunk[offset]'(by omega)
    let state := { state with bytes := state.bytes+1 }
    let next ← if byte == 10 then finishLine state limits else do
      if state.line.size ≥ limits.maxLineBytes then
        throw s!"line {state.lineNumber}: exceeds the maximum of {limits.maxLineBytes} bytes"
      pure { state with line := state.line.push byte }
    consumeBytes chunk limits remaining (offset+1) (by omega) next

def consumeChunk (chunk : ByteArray) (limits : Limits) (state : ParseState) :
    Except String ParseState :=
  consumeBytes chunk limits chunk.size 0 (by omega) state

def finishData (state : ParseState) (limits : Limits) : Except String (Dataset Number) := do
  let state ← if state.line.isEmpty then pure state else finishLine state limits
  if h : 0 < state.rows.size then
    pure ⟨state.rows, h⟩
  else
    throw "dataset contains no observations"

def readChunks (handle : IO.FS.Handle) (limits : Limits) (fuel : Nat)
    (state : ParseState) : IO (Except String (Dataset Number)) := do
  match fuel with
  | 0 => return .error s!"dataset exceeds the maximum of {limits.maxBytes} bytes"
  | fuel+1 =>
    let chunk ← handle.read (min 65536 (limits.maxBytes+1-state.bytes)).toUSize
    if chunk.isEmpty then return finishData state limits
    match consumeChunk chunk limits state with
    | .error reason => return .error reason
    | .ok next => readChunks handle limits fuel next

end Internal

/-- Parse bounded observations without first allocating a list of all lines. -/
def parseData (text : String) (limits : Limits := {}) : Except String (Dataset Number) := do
  if text.utf8ByteSize > limits.maxBytes then
    throw s!"dataset exceeds the maximum of {limits.maxBytes} bytes"
  let state ← Internal.consumeChunk text.toUTF8 limits {}
  Internal.finishData state limits

/-- Streaming binary ingestion bounds bytes, line buffers, and observation
count. UTF-8 is checked on complete lines, including comments. -/
def readDataFile (path : System.FilePath) (limits : Limits := {}) :
    IO (Except String (Dataset Number)) := do
  let metadata ← path.metadata
  if metadata.byteSize.toNat > limits.maxBytes then
    return .error s!"dataset exceeds the maximum of {limits.maxBytes} bytes"
  IO.FS.withFile path .read fun handle => do
    Internal.readChunks handle limits (limits.maxBytes+1) {}

def rationalData (data : Dataset Number) : Dataset ℚ where
  values := data.values.map (·.rational)
  nonempty := by simpa using data.nonempty

def floatingData (data : Dataset Number) : Dataset Float where
  values := data.values.map (·.floating)
  nonempty := by simpa using data.nonempty

end Stochastic.Input
