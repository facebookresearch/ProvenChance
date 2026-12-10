-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI
public import Stochastic.Randomness.NativeGrid
public import Stochastic.Algorithms.Freivalds

@[expose] public section

/-! Executable applications that do not compute an exact answer as an oracle.
The file parser and OS entropy source remain IO trust boundaries. The pure
native median and modular matrix checker are the functions bounded by the
library's probability theorems. -/

namespace Stochastic.CLI.Frontier

open Lean

inductive Command where
  | median
  | matrixCheck
  deriving BEq, DecidableEq

structure Config where
  command : Command
  path : System.FilePath
  samples : Nat := 4096
  halfBlocks : Nat := 20
  epsilon : ℚ := 1/4
  dimension : Nat := 0
  checkpoints : List Nat := []
  stopSign : Bool := false
  words : Option (List UInt64) := none
  json : Bool := false

def usage : String :=
  "provenchance median FILE [--samples N] [--blocks ODD] [--epsilon E] [--stop-sign --checkpoints N1,N2,...] [--seed-words random|W1,W2,...] [--json]\n" ++
  "provenchance matrix-check FILE --dimension N [--seed-words random|W1,W2,...] [--json]\n" ++
  "Median defaults: 4096 observations per block, 41 fresh block words, epsilon 1/4.\n" ++
  "Median estimates the population mean using a median of block means.\n" ++
  "Median uses native Float sums with a preflight range and round-off plan; no exact shadow sum.\n" ++
  "The known-range precision condition must hold. Total sampled observations are limited to 1000000.\n" ++
  "--stop-sign stops at the first predeclared checkpoint interval excluding zero.\n" ++
  "--checkpoints replaces --samples with 1..16 increasing counts; its simultaneous bound charges every declared checkpoint.\n" ++
  "Matrix FILE contains A, B, C in row-major order, one exact integer per line.\n" ++
  "Matrix dimension is in 1..128. The contract is A*B=C modulo 4294967291.\n" ++
  "The checker evaluates three matrix-vector products, without computing A*B.\n" ++
  "Every block or vector coordinate consumes one independent reference word.\n" ++
  "Random words come from one OS entropy request; the uniform joint source law is an external assumption.\n" ++
  "All words are reported for replay. Explicit vectors describe deterministic runs.\n" ++
  "Seed rejection is reported as an explicit inconclusive outcome."

def parseWords (text : String) : Except String (List UInt64) := do
  if text.length > 255 * 21 then throw "seed word vector exceeds the maximum text length"
  let parts := text.splitOn ","
  if parts.length > 255 then throw "seed word vector exceeds 255 words"
  parts.mapM fun part => do
    let n ← CLI.parseNatural part "--seed-words"
    if n < UInt64.size then return UInt64.ofNat n
    else throw "each seed word must be in 0..18446744073709551615"

def counts (config : Config) : List Nat :=
  if config.checkpoints.isEmpty then [config.samples] else config.checkpoints

def parseCheckpoints (text : String) : Except String (List Nat) := do
  if text.length > 16 * 21 then throw "checkpoint vector exceeds the maximum text length"
  let parts := text.splitOn ","
  if parts.length > 16 then throw "--checkpoints allows at most 16 counts"
  parts.mapM fun part => CLI.parseNatural part "--checkpoints"

def validate (config : Config) : Except String Config := do
  match config.command with
  | .median =>
      unless (counts config).all (fun n => 0 < n && n ≤ CLI.maxSamples) do
        throw "--samples must be in 1..1000000"
      unless (counts config).Pairwise (· < ·) do
        throw "--checkpoints must be strictly increasing"
      unless config.checkpoints.isEmpty || config.stopSign do
        throw "--checkpoints requires --stop-sign"
      unless (2*config.halfBlocks+1) * (counts config).sum ≤ CLI.maxSamples do
        throw "total sampled observations exceed 1000000"
      unless config.halfBlocks < 128 do throw "--blocks must be odd and in 1..255"
      unless 0 < config.epsilon do throw "--epsilon must be positive"
  | .matrixCheck =>
      unless 0 < config.dimension && config.dimension ≤ 128 do
        throw "--dimension must be in 1..128"
  return config

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--samples" :: text :: rest => do
      if config.command != .median then throw "--samples is available only for median"
      let n ← CLI.parseNatural text "--samples"
      parseOptions {config with samples := n} rest
  | "--blocks" :: text :: rest => do
      if config.command != .median then throw "--blocks is available only for median"
      let n ← CLI.parseNatural text "--blocks"
      unless 0 < n && n ≤ 255 && n % 2 = 1 do throw "--blocks must be odd and in 1..255"
      parseOptions {config with halfBlocks := n/2} rest
  | "--epsilon" :: text :: rest => do
      if config.command != .median then throw "--epsilon is available only for median"
      let ε ← CLI.parseTolerance text "--epsilon"
      parseOptions {config with epsilon := ε.value} rest
  | "--dimension" :: text :: rest => do
      if config.command != .matrixCheck then throw "--dimension is available only for matrix-check"
      let n ← CLI.parseNatural text "--dimension"
      parseOptions {config with dimension := n} rest
  | "--stop-sign" :: rest => do
      if config.command != .median then throw "--stop-sign is available only for median"
      parseOptions {config with stopSign := true} rest
  | "--checkpoints" :: text :: rest => do
      if config.command != .median then throw "--checkpoints is available only for median"
      let points ← parseCheckpoints text
      parseOptions {config with checkpoints := points} rest
  | "--seed-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--seed-words" :: text :: rest => do
      let words ← parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | [option] => .error s!"unrecognized or incomplete option: {option}"
  | option :: _ => .error s!"unrecognized option: {option}"

def resolveWords (config : Config) (n : Nat) : IO (EntropyVector.Words n) := do
  match config.words with
  | none => EntropyVector.fromSystem n
  | some supplied =>
      let array := supplied.toArray
      if h : array.size = n then
        return fun i => array[i.val]'(by rw [h]; exact i.isLt)
      else throw (IO.userError s!"expected exactly {n} seed words")

def commonFields (config : Config) {n : Nat} (words : EntropyVector.Words n) : List (String × Json) := [
  ("schema_version", toJson (1 : Nat)), ("version", toJson CLI.version),
  ("seed_words", toJson ((List.ofFn words).map (fun word => toString word.toNat))),
  ("seed_source", toJson (if config.words.isSome then "explicit_word_vector" else "system_entropy")),
  ("reference_seed_law", toJson "uniform_joint_uint64_vector"),
  ("ensemble_bound_proved", Json.bool true),
  ("bound_applies_to_this_run", Json.bool false),
  ("physical_source_law_proved", Json.bool false),
  ("seed_rejection_probability_exact", toJson (toString
    (1 - ((Seed64.prime : ℚ)^2 / UInt64.size)^n)))]

def render (config : Config) (fields : List (String × Json)) : String :=
  if config.json then (Json.mkObj fields).compress
  else String.intercalate "\n" (fields.map fun (key, value) => key ++ ": " ++ match value with
    | .str text => text
    | other => other.compress)

/-- Convert each input once, then check the common preflight contract. The
cost depends on input size, not the denominator of a sampled rational sum. -/
def preflight (observations : Dataset Input.Number) :
    Except String (Numeric.InputProfile observations.get) := do
  let mut values : Array Numeric.Budget.Value := #[]
  let mut R : ℚ := 0
  let mut conversion : ℚ := 0
  for input in observations.values do
    let some certificate := Numeric.certify input
      | throw "native floating estimator requires every input to have a finite Float representation"
    let value := Numeric.Budget.Value.ofCertificate certificate
    R := max R |value.represented|
    conversion := max conversion value.radius
    values := values.push value
  if h : values.size = observations.values.size then
    let get (i : Fin observations.values.size) := values[i.val]'(by rw [h]; exact i.isLt)
    match Numeric.InputProfile.checked observations.get get R conversion with
    | some profile => return profile
    | none => throw "input conversion contract failed"
  else throw "input conversion length mismatch"

def medianReport (config : Config) (observations : Dataset Input.Number)
    (profile : Numeric.InputProfile observations.get)
    (words : EntropyVector.Words (2*config.halfBlocks+1)) : Except String (List (String × Json)) := do
  let some setup := profile.setup config.samples
    | throw "sample count or input range exceeds the finite native mean plan"
  unless NativeMedian.precision profile config.samples config.epsilon do
    throw "known-range precision condition failed; increase --samples or --epsilon"
  if hnp : config.samples ≤ Seed64.prime then
    let output := NativeMedian.seededEvaluate config.halfBlocks config.samples hnp
      (Residue.expand observations.nonempty profile.values) words
    let fields := commonFields config words ++ [
      ("algorithm", toJson "native_median_v1"), ("rows", toJson observations.values.size),
      ("estimator_target", toJson "population_mean"),
      ("samples_per_block", toJson config.samples), ("blocks", toJson (2*config.halfBlocks+1)),
      ("known_represented_range_exact", toJson (toString profile.range)),
      ("input_conversion_allowance_exact", toJson (toString profile.conversion)),
      ("numerical_allowance_exact", toJson (toString setup.numerical.radius)),
      ("residue_bias_allowance_exact", toJson (toString (NativeMedian.biasAllowance profile))),
      ("deviation_threshold_exact", toJson (toString (NativeMedian.threshold profile setup config.epsilon))),
      ("vacuous_interval", Json.bool (decide (profile.range ≤ NativeMedian.threshold profile setup config.epsilon))),
      ("successful_error_probability_bound_exact", toJson (toString ((8/9 : ℚ)^(2*config.halfBlocks+1))))]
    match output with
    | none => return fields ++ [("outcome", toJson "seed_rejected")]
    | some median => return fields ++ [("outcome", toJson "estimate"),
        ("estimate_exact", toJson (toString median))]
  else throw "sample horizon exceeds the prime field"

/-- All numerical and precision checks are completed before requesting the
random words. An invalid later checkpoint cannot be hidden by early stopping. -/
def prepareGrid (config : Config) {m : Nat} {input : Fin m → Input.Number}
    (profile : Numeric.InputProfile input) : Except String (Array (NativeMedian.Checkpoint profile)) := do
  let points ← (counts config).mapM fun n => do
    let some setup := profile.setup n
      | throw "sample count or input range exceeds the finite native mean plan"
    if hε : 0 < config.epsilon then
      if hp : NativeMedian.precision profile n config.epsilon then
        if hnp : n ≤ Seed64.prime then
          return ({
            samples := n
            setup := setup
            field_horizon := hnp
            epsilon := config.epsilon
            epsilon_positive := hε
            precision_valid := hp} : NativeMedian.Checkpoint profile)
        else throw "sample horizon exceeds the prime field"
      else throw "known-range precision condition failed at a checkpoint; increase counts or --epsilon"
    else throw "--epsilon must be positive"
  return points.toArray

def gridReport (config : Config) (observations : Dataset Input.Number)
    (profile : Numeric.InputProfile observations.get)
    (points : Array (NativeMedian.Checkpoint profile))
    (words : EntropyVector.Words (2*config.halfBlocks+1)) : List (String × Json) := Id.run do
  let grid (i : Fin points.size) := points[i.val]
  let base := commonFields config words ++ [
    ("algorithm", toJson "native_median_sign_grid_v1"),
    ("estimator_target", toJson "population_mean"),
    ("rows", toJson observations.values.size), ("blocks", toJson (2*config.halfBlocks+1)),
    ("known_represented_range_exact", toJson (toString profile.range)),
    ("input_conversion_allowance_exact", toJson (toString profile.conversion)),
    ("residue_bias_allowance_exact", toJson (toString (NativeMedian.biasAllowance profile))),
    ("declared_checkpoints", toJson (points.toList.map (·.samples))),
    ("simultaneous_error_probability_bound_exact", toJson (toString
      (min 1 ((points.size : ℚ) * (8/9 : ℚ)^(2*config.halfBlocks+1)))))]
  if (FieldSeeds.decode words).isNone then
    return base ++ [("outcome", toJson "seed_rejected"), ("visited_checkpoints", toJson ([] : List Json))]
  let result := NativeMedian.runSign (fun i => (grid i).output observations.nonempty config.halfBlocks words)
    (fun i => (grid i).radius) (List.finRange points.size)
  let visited := result.observations.map fun (i, observation) => Json.mkObj <| [
    ("samples_per_block", toJson (grid i).samples),
    ("numerical_allowance_exact", toJson (toString (grid i).setup.numerical.radius)),
    ("deviation_threshold_exact", toJson (toString (grid i).radius)),
    ("vacuous_interval", Json.bool (decide (profile.range ≤ (grid i).radius)))] ++ match observation with
    | none => [("outcome", toJson "seed_rejected")]
    | some q => [("outcome", toJson "estimate"), ("estimate_exact", toJson (toString q))]
  let fields := base ++ [("visited_checkpoints", toJson visited)]
  match result.selected with
  | none => return fields ++ [("outcome", toJson "no_sign_conclusion")]
  | some (i, q) => return fields ++ [
      ("outcome", toJson "sign_conclusion"),
      ("selected_samples_per_block", toJson (grid i).samples),
      ("estimate_exact", toJson (toString q)),
      ("deviation_threshold_exact", toJson (toString (grid i).radius)),
      ("vacuous_interval", Json.bool (decide (profile.range ≤ (grid i).radius))),
      ("sign", toJson (if 0 < q then "positive" else "negative"))]

def matrixReport (config : Config) (observations : Dataset Input.Number)
    (words : EntropyVector.Words config.dimension) : Except String (List (String × Json)) := do
  let n := config.dimension
  unless observations.values.size = 3*n*n do
    throw s!"matrix input requires exactly {3*n*n} integers"
  let mut integers : Array Int := #[]
  for input in observations.values do
    unless input.rational.den = 1 do throw "matrix entries must be exact integers"
    integers := integers.push input.rational.num
  if h : integers.size = 3*n*n then
    let matrix (offset : Nat) (hoffset : offset < 3) : Freivalds.MatrixN Seed64.prime n :=
      fun i j => (integers[offset*n*n+i.val*n+j.val]'(by rw [h]; nlinarith [i.isLt, j.isLt]) :
        ZMod Seed64.prime)
    let result := Freivalds.seededCheck (matrix 0 (by decide)) (matrix 1 (by decide))
      (matrix 2 (by decide)) words
    return commonFields config words ++ [
      ("algorithm", toJson "freivalds_mod_prime_v1"), ("dimension", toJson n),
      ("modulus", toJson Seed64.prime), ("matrix_vector_products", toJson (3 : Nat)),
      ("false_accept_probability_bound_exact", toJson (toString (1 / (Seed64.prime : ℚ)))),
      ("outcome", toJson (match result with
        | none => "seed_rejected"
        | some true => "accept_mod_prime"
        | some false => "reject_mod_prime"))]
  else throw "matrix conversion length mismatch"

def runConfig (config : Config) : IO UInt32 := do
  let observations ← match ← Input.readDataFile config.path with
    | .ok data => pure data
    | .error reason => throw (IO.userError reason)
  let fields ← match config.command with
    | .median => do
        let profile ← match preflight observations with
          | .ok profile => pure profile
          | .error reason => throw (IO.userError reason)
        let points ← match prepareGrid config profile with
          | .ok points => pure points
          | .error reason => throw (IO.userError reason)
        let words ← resolveWords config (2*config.halfBlocks+1)
        if config.stopSign then pure (gridReport config observations profile points words)
        else
          match medianReport config observations profile words with
          | .ok fields => pure fields
          | .error reason => throw (IO.userError reason)
    | .matrixCheck => do
        let words ← resolveWords config config.dimension
        match matrixReport config observations words with
        | .ok fields => pure fields
        | .error reason => throw (IO.userError reason)
  IO.println (render config fields)
  return 0

def run (args : List String) : IO UInt32 := do
  if args.isEmpty || args == ["--help"] || args == ["-h"] then
    IO.println (usage ++ "\n\n" ++ CLI.usage)
    return 0
  let command := match args with
    | "median" :: _ => some Command.median
    | "matrix-check" :: _ => some Command.matrixCheck
    | _ => none
  match command, args with
  | some _, [_name, "--help"] => IO.println usage; return 0
  | some command, _name :: path :: rest =>
      match parseOptions {command := command, path := path} rest with
      | .error reason => IO.eprintln reason; return 2
      | .ok config =>
          try runConfig config
          catch error => IO.eprintln error.toString; return 1
  | some _, _ => IO.eprintln usage; return 2
  | none, _ => CLI.run args

end Stochastic.CLI.Frontier
