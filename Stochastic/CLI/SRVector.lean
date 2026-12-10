-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.Even
public import Stochastic.Randomness.NativeSRBounds

@[expose] public section

/-! Fixed-vector stochastic rounding on bounded rational input files. Inputs,
weights, cells and thresholds are prepared before entropy is requested.
The report observes one native execution and states its complete-key moment
bound. Every accepted plan has zero rounding rejection for every key. -/

namespace Stochastic.CLI.SRVector

open Lean
open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

structure Config where
  path : System.FilePath
  moment : Nat := 4
  threshold : ℚ := 1/1000000000000
  words : Option (List UInt64) := none
  json : Bool := false

structure Validated where
  config : Config
  moment_low : 4 ≤ config.moment
  moment_high : config.moment ≤ 32
  moment_even : config.moment%2 = 0
  threshold_positive : 0 < config.threshold

def Validated.m (validated : Validated) : Nat := validated.config.moment/2

theorem Validated.m_positive (validated : Validated) : 0 < validated.m := by
  have h := validated.moment_low
  unfold Validated.m
  omega

theorem Validated.field_budget (validated : Validated) : validated.m*2 ≤ BinaryGenerator.cardinal := by
  have h := validated.moment_high
  have hm : validated.m ≤ 16 := by unfold Validated.m; omega
  change validated.m*2 ≤ 4294967296
  omega

def usage : String :=
  "provenchance sr-vector FILE [--moment 4|6|...|32] [--threshold T] [--seed-words random|W1,...] [--json]\n" ++
  "Each non-comment row is VALUE or VALUE,WEIGHT; both accept exact decimals or integer fractions.\n" ++
  "FloatLib prepares finite binary64 endpoints, then the GF(2^32) counter drives native choices.\n" ++
  "The error is the exact weighted linear form of the stored native output vector.\n" ++
  "The declared joint uniform key law bounds error beyond T plus the finite-word drift allowance.\n" ++
  "Defaults: moment 4, threshold 1e-12, weight 1. Limits: 16384 rows, 16 MiB,\n" ++
  "4096 bits per rational component and 8192 bits in their common denominator."

def parseRational (text : String) : Except String ℚ := do
  let text := text.trimAscii.toString
  unless text.length ≤ 4096 do throw "rational text exceeds 4096 characters"
  let value ← match text.splitOn "/" with
    | [decimal] => do
        let number ← Input.parseNumber decimal
        pure number.rational
    | [numerator,denominator] => do
        let some n := numerator.trimAscii.toString.toInt?
          | throw "fraction numerator must be an integer"
        let some d := denominator.trimAscii.toString.toNat?
          | throw "fraction denominator must be a positive integer"
        unless 0 < d do throw "fraction denominator must be positive"
        pure ((n : ℚ)/d)
    | _ => throw "expected an exact decimal or an integer fraction"
  unless value.num.natAbs.log2+1 ≤ 4096 && value.den.log2+1 ≤ 4096 do
    throw "rational component exceeds 4096 bits"
  return value

def validate (config : Config) : Except String Validated := do
  if hlo : 4 ≤ config.moment then
    if hhi : config.moment ≤ 32 then
      if heven : config.moment%2 = 0 then
        if ht : 0 < config.threshold then
          if let some words := config.words then
            unless words.length = config.moment/2 do throw s!"expected exactly {config.moment/2} seed words"
          return ⟨config,hlo,hhi,heven,ht⟩
        else throw "--threshold must be positive"
      else throw "--moment must be even and in 4..32"
    else throw "--moment must be even and in 4..32"
  else throw "--moment must be even and in 4..32"

def parseOptions (config : Config) : List String → Except String Validated
  | [] => validate config
  | "--moment" :: text :: rest => do
      let moment ← CLI.parseNatural text "--moment"
      parseOptions {config with moment := moment} rest
  | "--threshold" :: text :: rest => do
      let threshold ← parseRational text
      parseOptions {config with threshold := threshold} rest
  | "--seed-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--seed-words" :: text :: rest => do
      let words ← CLI.Certify.parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | option :: _ => .error s!"unknown or incomplete option: {option}"

structure Row where
  value : ℚ
  weight : ℚ := 1

def parseRow (text : String) : Except String Row := do
  match text.splitOn "," with
  | [value] => return ⟨← parseRational value,1⟩
  | [value,weight] => return ⟨← parseRational value,← parseRational weight⟩
  | _ => throw "expected VALUE or VALUE,WEIGHT"

namespace Internal

def maxBytes : Nat := 16*1024*1024
def maxRows : Nat := 16384
def maxLines : Nat := 32768
def maxLineBytes : Nat := 8193

structure ParseState where
  bytes : Nat := 0
  lineNumber : Nat := 1
  line : ByteArray := ByteArray.empty
  rows : Array Row := #[]
  commonDenominator : Nat := 1

def finishLine (state : ParseState) : Except String ParseState := do
  unless state.lineNumber ≤ maxLines do throw "input exceeds 32768 raw lines"
  let some text := String.fromUTF8? state.line | throw "input is not valid UTF-8"
  let text := text.trimAscii.toString
  let next ← if text.isEmpty || text.startsWith "#" then pure state else do
    unless state.rows.size < maxRows do throw "input exceeds 16384 rows"
    let row ← (parseRow text).mapError (fun reason => s!"line {state.lineNumber}: {reason}")
    let denominator := Nat.lcm (Nat.lcm state.commonDenominator row.value.den) row.weight.den
    unless denominator.log2+1 ≤ 8192 do throw "common input denominator exceeds 8192 bits"
    pure {state with rows := state.rows.push row,commonDenominator := denominator}
  return {next with lineNumber := next.lineNumber+1,line := ByteArray.empty}

def consumeBytes (chunk : ByteArray) :
    (remaining offset : Nat) → offset+remaining ≤ chunk.size → ParseState → Except String ParseState
  | 0,_,_,state => pure state
  | remaining+1,offset,bound,state => do
      unless state.bytes < maxBytes do throw "input exceeds 16 MiB"
      let byte := chunk[offset]'(by omega)
      let state := {state with bytes := state.bytes+1}
      let next ← if byte == 10 then finishLine state else do
        unless state.line.size < maxLineBytes do throw s!"line {state.lineNumber}: exceeds 8193 bytes"
        pure {state with line := state.line.push byte}
      consumeBytes chunk remaining (offset+1) (by omega) next

def finish (state : ParseState) : Except String (Dataset Row) := do
  let state ← if state.line.isEmpty then pure state else finishLine state
  if h : 0 < state.rows.size then return ⟨state.rows,h⟩
  else throw "input contains no rows"

def readChunks (handle : IO.FS.Handle) : Nat → ParseState → IO (Except String (Dataset Row))
  | 0,_ => return .error "input exceeds 16 MiB"
  | fuel+1,state => do
      let chunk ← handle.read (min 65536 (maxBytes+1-state.bytes)).toUSize
      if chunk.isEmpty then return finish state
      match consumeBytes chunk chunk.size 0 (by omega) state with
      | .error reason => return .error reason
      | .ok next => readChunks handle fuel next

end Internal

def readRows (path : System.FilePath) : IO (Except String (Dataset Row)) := do
  let metadata ← path.metadata
  if Internal.maxBytes < metadata.byteSize.toNat then return .error "input exceeds 16 MiB"
  IO.FS.withFile path .read fun handle => Internal.readChunks handle (Internal.maxBytes+1) {}

def resolveWords (validated : Validated) : IO (EntropyVector.Words validated.m) := do
  match validated.config.words with
  | none => EntropyVector.fromSystem validated.m
  | some words =>
      let words := words.toArray
      if h : words.size = validated.m then
        return fun i => words[i.val]'(by rw [h]; exact i.isLt)
      else throw (IO.userError "seed word count changed after validation")

def report {N : Nat} (validated : Validated) (plan : Stochastic.SRVector.Plan N)
    (weights : Vector ℚ N) (words : EntropyVector.Words validated.m) : List (String × Json) :=
  let result := plan.execute words
  let weight := fun i : Fin N => weights[i.val]
  let error := ∑ i : Fin N, weight i*(Numeric.IEEE.observed result.values[i.val]-(plan.cell i).input)
  let drift := plan.drift weight
  let allowance := plan.driftBound weight
  let threshold := validated.config.threshold
  [
    ("schema_version",toJson (1 : Nat)),("version",toJson CLI.version),
    ("algorithm",toJson "native_fixed_vector_binary64_sr_v1"),("target_format",toJson "binary64"),
    ("rows",toJson N),("maximal_moment",toJson validated.config.moment),
    ("independence_order",toJson (2*validated.m)),("key_bits",toJson (64*validated.m)),
    ("seed_words",toJson ((List.ofFn words).map (fun word => toString word.toNat))),
    ("seed_source",toJson (if validated.config.words.isSome then "explicit_word_vector" else "system_entropy")),
    ("reference_seed_law",toJson "uniform_joint_uint64_vector"),
    ("ensemble_bound_proved",Json.bool true),("physical_source_law_proved",Json.bool false),
    ("seed_rejection_probability_exact",toJson "0"),("rounding_failure_probability_exact",toJson "0"),
    ("rounding_implementation",toJson "FloatLib_endpoints_add_and_truncate_word_threshold"),
    ("error_observation",toJson "exact_linear_form_of_stored_native_float_vector"),
    ("generator_coefficients",toJson ((List.ofFn (BinaryGenerator.wordEquiv validated.m words)).map
      (fun value => toString value.val))),
    ("sample_words",toJson (result.words.toList.map (fun word => toString word.val))),
    ("input_exact",toJson ((List.ofFn plan.cell).map (fun cell => toString cell.input))),
    ("weights_exact",toJson (weights.toList.map toString)),
    ("output_bits",toJson (result.values.toList.map (fun value => toString value.toBits.toNat))),
    ("output_exact",toJson (result.values.toList.map (fun value => toString (Numeric.IEEE.observed value)))),
    ("magnitude_lower_bits",toJson ((List.ofFn plan.cell).map (fun cell =>
      toString (Float.ofModel (Model.toFloatModel (SRCell.lower FloatFormat.binary64 cell.input))).toBits.toNat))),
    ("magnitude_upper_bits",toJson ((List.ofFn plan.cell).map (fun cell =>
      toString (Float.ofModel (Model.toFloatModel (SRCell.upper FloatFormat.binary64 cell.input))).toBits.toNat))),
    ("endpoint_gaps_exact",toJson ((List.ofFn plan.cell).map (fun cell => toString cell.gap))),
    ("ideal_magnitude_upper_probabilities_exact",toJson ((List.ofFn plan.cell).map
      (fun cell => toString (SRCell.probability FloatFormat.binary64 cell.input)))),
    ("executed_magnitude_upper_probabilities_exact",toJson ((List.ofFn plan.cell).map
      (fun cell => toString cell.roundProbability))),
    ("coordinate_drift_exact",toJson ((List.ofFn plan.cell).map (fun cell => toString cell.drift))),
    ("weighted_error_exact",toJson (toString error)),("weighted_error_mean_exact",toJson (toString drift)),
    ("finite_word_drift_allowance_exact",toJson (toString allowance)),
    ("squared_gap_energy_exact",toJson (toString (plan.energy weight))),
    ("centered_even_moment_upper_bound_exact",toJson (toString (plan.momentBound weight validated.m))),
    ("requested_threshold_exact",toJson (toString threshold)),
    ("error_threshold_exact",toJson (toString (threshold+allowance))),
    ("error_probability_upper_bound_exact",toJson (toString (plan.tailBound weight validated.m threshold))),
    ("threshold_exceeded",toJson (decide (threshold+allowance ≤ |error|)))
  ]

theorem reported_probability_bound {N : Nat} (validated : Validated) (plan : Stochastic.SRVector.Plan N)
    (weights : Vector ℚ N) :
    (EntropyVector.seedProgram validated.m).law.toMeasure.real
      {source | (validated.config.threshold+plan.driftBound (fun i => weights[i.val]) : ℝ) ≤
        |(plan.weightedError (fun i => weights[i.val]) source : ℝ)|} ≤
      (plan.tailBound (fun i => weights[i.val]) validated.m validated.config.threshold : ℝ) :=
  plan.clipped_tail validated.m_positive (le_refl _) validated.field_budget _ _ validated.threshold_positive

def runConfig (validated : Validated) : IO UInt32 := do
  let rows ← match ← readRows validated.config.path with
    | .error reason => throw (IO.userError reason)
    | .ok rows => pure rows
  let rows : Vector Row rows.values.size := ⟨rows.values,rfl⟩
  let inputs := rows.map Row.value
  let weights := rows.map Row.weight
  if horizon : rows.size ≤ BinaryGenerator.cardinal then
    let prepared ← match Stochastic.SRVector.prepare inputs horizon with
      | .error reason => throw (IO.userError reason)
      | .ok prepared => pure prepared
    let words ← resolveWords validated
    let fields := report validated prepared.plan weights words
    if validated.config.json then IO.println (Json.mkObj fields).compress
    else
      IO.println s!"Rounded {rows.size} values with moment {validated.config.moment}."
      IO.println (Json.mkObj fields).pretty
    return 0
  else throw (IO.userError "input exceeds the polynomial counter domain")

def run (args : List String) : IO UInt32 := do
  match args with
  | "sr-vector" :: rest =>
      if rest.contains "--help" then IO.println usage; return 0
      match rest with
      | [] => IO.eprintln usage; return 2
      | path :: options =>
          match parseOptions {path := path} options with
          | .error reason => IO.eprintln reason; return 2
          | .ok validated =>
              try runConfig validated
              catch error => IO.eprintln error.toString; return 1
  | ["--help"] =>
      let status ← CLI.Even.run args
      IO.println usage
      return status
  | other => CLI.Even.run other

end Stochastic.CLI.SRVector
