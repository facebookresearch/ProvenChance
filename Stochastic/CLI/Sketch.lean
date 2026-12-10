-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.Certify
public import Stochastic.Sketch.AMSInterval

@[expose] public section

/-! A real-data frequency sketch. The file contains integer key identifiers,
not a table of exact frequencies. Accumulators are computed once; neither
the true frequency moment nor a frequency table is evaluated for the report.
-/

namespace Stochastic.CLI.Sketch

open Lean
open scoped BigOperators

structure Config where
  path : System.FilePath
  rows : Nat := 128
  epsilon : ℚ := 1/2
  words : Option (List UInt64) := none
  json : Bool := false

def maxWork : Nat := 1000000

def usage : String :=
  "provenchance sketch-f2 FILE [--rows B] [--epsilon E] [--seed-words random|W1,W2,...] [--json]\n" ++
  "FILE contains one integer key in 0..4294967295 per observation; repeated keys are retained.\n" ++
  "Defaults: 128 independent sketch rows and relative error 1/2.\n" ++
  "Each row uses four-wise signs from its own two complete UInt64 source words.\n" ++
  "The stream is visited once with B integer accumulators; frequencies and the true F2 are not computed.\n" ++
  "The rational interval has ensemble noncoverage at most min(1, 2/(B*E^2)).\n" ++
  "Rows: 1..2048; 0<E<1; rows times stream length at most 1000000.\n" ++
  "All source words and accumulator values are reported for independent replay."

def validate (config : Config) : Except String Config := do
  unless 0 < config.rows && config.rows ≤ 2048 do throw "--rows must be in 1..2048"
  unless 0 < config.epsilon && config.epsilon < 1 do throw "--epsilon must be strictly between 0 and 1"
  return config

def plan (config : Config) : Except String AMS.Plan := do
  if hrows : 0 < config.rows ∧ config.rows ≤ 2048 then
    if hepsilon : 0 < config.epsilon ∧ config.epsilon < 1 then
      return ⟨config.rows,hrows.1,config.epsilon,hepsilon.1,hepsilon.2⟩
    else throw "--epsilon must be strictly between 0 and 1"
  else throw "--rows must be in 1..2048"

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--rows" :: text :: rest => do
      let rows ← CLI.parseNatural text "--rows"
      parseOptions {config with rows := rows} rest
  | "--epsilon" :: text :: rest => do
      let epsilon ← CLI.parseTolerance text "--epsilon"
      parseOptions {config with epsilon := epsilon.value} rest
  | "--seed-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--seed-words" :: text :: rest => do
      let words ← Certify.parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | [option] => .error s!"unrecognized or incomplete option: {option}"
  | option :: _ => .error s!"unrecognized option: {option}"

def prepare (plan : AMS.Plan) (observations : Dataset Input.Number) : Except String AMS.NonemptyStream := do
  unless plan.rows*observations.values.size ≤ maxWork do
    throw "rows times stream length exceeds 1000000 updates"
  let mut result : Array AMS.Key := #[]
  for number in observations.values do
    unless number.rational.den = 1 && 0 ≤ number.rational.num do
      throw "stream keys must be nonnegative exact integers"
    let key := number.rational.num.toNat
    if h : key < BinaryGenerator.cardinal then result := result.push ⟨key,h⟩
    else throw "stream keys must be in 0..4294967295"
  let values := result.toList
  if h : values = [] then throw "stream must contain at least one key"
  else return ⟨values,h⟩

def report (config : Config) (plan : AMS.Plan) (data : AMS.NonemptyStream)
    (words : EntropyVector.Words (plan.rows*2)) :
    List (String × Json) :=
  let sums := AMS.stream (AMS.keys plan.rows words) data.values
  let estimate := AMS.fromAccumulators sums
  let points := AMS.interval estimate plan.epsilon
  let probability : ℚ := min 1 (2/((plan.rows : ℚ)*plan.epsilon^2))
  [
    ("schema_version",toJson (1 : Nat)), ("version",toJson CLI.version),
    ("algorithm",toJson "ams_frequency_v1"), ("observations",toJson data.values.length),
    ("rows",toJson plan.rows), ("key_bits",toJson (32 : Nat)),
    ("field_modulus",toJson "x^32+x^22+x^2+x+1"),
    ("generator_degree",toJson (3 : Nat)), ("seed_words_per_row",toJson (2 : Nat)),
    ("accumulators",toJson (sums.toList.map toString)),
    ("estimate_exact",toJson (toString estimate)),
    ("relative_error_exact",toJson (toString plan.epsilon)),
    ("interval_lower_exact",toJson (toString points.lower)),
    ("interval_upper_exact",toJson (toString points.upper)),
    ("noncoverage_probability_bound_exact",toJson (toString probability)),
    ("arithmetic",toJson "unbounded_integer_sums_and_exact_rational_mean"),
    ("seed_words",toJson ((List.ofFn words).map (fun word => toString word.toNat))),
    ("seed_source",toJson (if config.words.isSome then "explicit_word_vector" else "system_entropy")),
    ("reference_seed_law",toJson "uniform_joint_uint64_vector"),
    ("seed_rejection_probability_exact",toJson "0"),
    ("ensemble_bound_proved",Json.bool true), ("physical_source_law_proved",Json.bool false)]

def runConfig (config : Config) : IO UInt32 := do
  let plan ← match plan config with
    | .ok plan => pure plan
    | .error reason => throw (IO.userError reason)
  let observations ← match ← Input.readDataFile config.path with
    | .ok data => pure data
    | .error reason => throw (IO.userError reason)
  let data ← match prepare plan observations with
    | .ok data => pure data
    | .error reason => throw (IO.userError reason)
  let sourceConfig : Frontier.Config :=
    {command := .matrixCheck,path := config.path,words := config.words,json := config.json}
  let words ← Frontier.resolveWords sourceConfig (plan.rows*2)
  IO.println (Frontier.render sourceConfig (report config plan data words))
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | ["sketch-f2","--help"] => IO.println usage; return 0
  | "sketch-f2" :: path :: rest =>
    match parseOptions {path := path} rest with
    | .error reason => IO.eprintln reason; return 2
    | .ok config =>
      try runConfig config
      catch error => IO.eprintln error.toString; return 1
  | [] | ["--help"] | ["-h"] => IO.println (usage ++ "\n\n" ++ Certify.usage ++ "\n\n" ++ Anytime.usage ++ "\n\n" ++ Frontier.usage ++ "\n\n" ++ CLI.usage); return 0
  | _ => Certify.run args

end Stochastic.CLI.Sketch
