-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.Anytime
public import Stochastic.Statistics.SeededTrials

@[expose] public section

/-! Statistical validation of an executed randomized algorithm on fixed input.
The matrix product is checked once as the validation oracle, before entropy
is requested. Each trial then executes the existing three-product checker on
a disjoint complete word block. Unavailable executions count as failures. -/

namespace Stochastic.CLI.Certify

open Lean
open scoped Matrix

structure Config where
  path : System.FilePath
  dimension : Nat := 0
  trials : Nat := 128
  level : ℚ := 1/20
  epsilon : ℚ := 1/10
  fuel : Nat := 48
  words : Option (List UInt64) := none
  json : Bool := false

def usage : String :=
  "provenchance certify matrix-check FILE --dimension N [--trials B] [--delta D] [--epsilon E] [--bits K] [--seed-words random|W1,W2,...] [--json]\n" ++
  "Defaults: 128 trials, error level 0.05, maximum failure probability 0.1, 48 bisections.\n" ++
  "Validation computes A*B=C modulo 4294967291 once before requesting entropy.\n" ++
  "A failure is disagreement with that truth, or an unavailable checker result.\n" ++
  "Each trial consumes its own complete word block; all words are reported for replay.\n" ++
  "Clopper-Pearson endpoints and comparisons use exact integer and rational arithmetic.\n" ++
  "The false-certification probability is bounded by D under the uniform joint word law.\n" ++
  "Dimension: 1..128; trials: 1..256; total words: at most 4096; bisections: 1..64."

def parseWords (text : String) : Except String (List UInt64) := do
  unless text.length ≤ EntropyVector.maxWords*21 do throw "seed word vector exceeds its text limit"
  let parts := text.splitOn ","
  unless parts.length ≤ EntropyVector.maxWords do throw "seed word vector exceeds 4096 words"
  parts.mapM fun part => do
    let value ← CLI.parseNatural part "--seed-words"
    if value < UInt64.size then return UInt64.ofNat value
    else throw "each seed word must be in 0..18446744073709551615"

def validate (config : Config) : Except String Config := do
  unless 0 < config.dimension && config.dimension ≤ 128 do throw "--dimension must be in 1..128"
  unless 0 < config.trials && config.trials ≤ 256 do throw "--trials must be in 1..256"
  unless config.trials*config.dimension ≤ EntropyVector.maxWords do
    throw "trial word request exceeds 4096 words"
  unless 0 < config.level && config.level < 1 do throw "--delta must be strictly between 0 and 1"
  unless 0 < config.epsilon && config.epsilon < 1 do throw "--epsilon must be strictly between 0 and 1"
  unless 0 < config.fuel && config.fuel ≤ 64 do throw "--bits must be in 1..64"
  return config

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--dimension" :: text :: rest => do
      let value ← CLI.parseNatural text "--dimension"
      parseOptions {config with dimension := value} rest
  | "--trials" :: text :: rest => do
      let value ← CLI.parseNatural text "--trials"
      parseOptions {config with trials := value} rest
  | "--bits" :: text :: rest => do
      let value ← CLI.parseNatural text "--bits"
      parseOptions {config with fuel := value} rest
  | "--delta" :: text :: rest => do
      let value ← CLI.parseTolerance text "--delta"
      parseOptions {config with level := value.value} rest
  | "--epsilon" :: text :: rest => do
      let value ← CLI.parseTolerance text "--epsilon"
      parseOptions {config with epsilon := value.value} rest
  | "--seed-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--seed-words" :: text :: rest => do
      let words ← parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | [option] => .error s!"unrecognized or incomplete option: {option}"
  | option :: _ => .error s!"unrecognized option: {option}"

structure Matrices (n : Nat) where
  A : Freivalds.MatrixN Seed64.prime n
  B : Freivalds.MatrixN Seed64.prime n
  C : Freivalds.MatrixN Seed64.prime n

def prepare (n : Nat) (observations : Dataset Input.Number) : Except String (Matrices n) := do
  unless observations.values.size = 3*n*n do throw "expected exactly 3*N*N matrix entries"
  let mut entries : Array (ZMod Seed64.prime) := #[]
  for input in observations.values do
    unless input.rational.den = 1 do throw "matrix entries must be exact integers"
    entries := entries.push (input.rational.num : ZMod Seed64.prime)
  if h : entries.size = 3*n*n then
    let matrix (offset : Nat) (hoffset : offset < 3) : Freivalds.MatrixN Seed64.prime n :=
      fun i j => entries[offset*n*n+i.val*n+j.val]'(by rw [h]; nlinarith [i.isLt, j.isLt])
    return ⟨matrix 0 (by decide), matrix 1 (by decide), matrix 2 (by decide)⟩
  else throw "matrix conversion length mismatch"

def failed (truth : Bool) : Option Bool → Bool
  | none => true
  | some answer => answer != truth

def results (trials : Nat) {n : Nat} (matrices : Matrices n)
    (source : EntropyVector.Words (trials*n)) : Vector (Option Bool) trials :=
  Vector.ofFn fun trial => Freivalds.seededCheck matrices.A matrices.B matrices.C
    (SeededTrials.blockEquiv trials n source trial)

theorem results_count (trials : Nat) {n : Nat} (matrices : Matrices n) (truth : Bool)
    (source : EntropyVector.Words (trials*n)) :
    SeededTrials.count (fun i : Fin trials => failed truth (results trials matrices source)[i.val]) =
      SeededTrials.nativeCount trials n
        (fun words => failed truth (Freivalds.seededCheck matrices.A matrices.B matrices.C words)) source := by
  simp only [results, Vector.getElem_ofFn, SeededTrials.nativeCount]

def certified (config : Config) (matrices : Matrices config.dimension) (truth : Bool)
    (source : EntropyVector.Words (config.trials*config.dimension)) : Bool :=
  ClopperPearson.accepts config.trials
    (SeededTrials.count (fun i : Fin config.trials =>
      failed truth (results config.trials matrices source)[i.val])).val
    config.level config.epsilon config.fuel

/-- The decision made from the cached native trial results controls false
certification of that checker's actual failure probability, including
unavailable executions. The count law is derived from the word-block codec. -/
theorem false_certification (config : Config) (matrices : Matrices config.dimension) (truth : Bool)
    (hlevel : 0 < config.level) (hlevel1 : config.level < 1) :
    (EntropyVector.seedProgram (config.trials*config.dimension)).law.toOuterMeasure {source |
      certified config matrices truth source = true ∧
        (config.epsilon : ℝ) < BinomialTrials.probability (SeededTrials.referenceTrial config.dimension
          (fun words => failed truth (Freivalds.seededCheck matrices.A matrices.B matrices.C words)))} ≤
      ENNReal.ofReal (config.level : ℝ) := by
  have h := SeededTrials.false_certification config.trials config.dimension
    (fun words => failed truth (Freivalds.seededCheck matrices.A matrices.B matrices.C words))
    config.level config.epsilon config.fuel hlevel hlevel1
  simpa only [certified, results_count, SeededTrials.accepts] using h

def report (config : Config) (matrices : Matrices config.dimension) (truth : Bool)
    (words : EntropyVector.Words (config.trials*config.dimension)) : List (String × Json) := Id.run do
  let output := results config.trials matrices words
  let failures := SeededTrials.count (fun i : Fin config.trials => failed truth output[i.val])
  let unavailable := output.toList.count none
  let points := ClopperPearson.interval config.trials failures.val config.level config.fuel
  return [
    ("schema_version", toJson (1 : Nat)), ("version", toJson CLI.version),
    ("algorithm", toJson "certify_freivalds_v1"), ("dimension", toJson config.dimension),
    ("modulus", toJson Seed64.prime), ("validation_product_equal", toJson truth),
    ("validation_matrix_products", toJson (1 : Nat)), ("matrix_vector_products_per_trial", toJson (3 : Nat)),
    ("trials", toJson config.trials), ("failures", toJson failures.val),
    ("unavailable_trials", toJson unavailable), ("bisections", toJson config.fuel),
    ("requested_error_level_exact", toJson (toString config.level)),
    ("maximum_failure_probability_exact", toJson (toString config.epsilon)),
    ("endpoint_lower_exact", toJson (toString points.lower)),
    ("endpoint_upper_exact", toJson (toString points.upper)),
    ("endpoint_width_exact", toJson (toString (points.upper-points.lower))),
    ("outcome", toJson (if points.upper ≤ config.epsilon then "certified" else "inconclusive")),
    ("failure_definition", toJson "wrong_modular_answer_or_unavailable"),
    ("seed_words", toJson ((List.ofFn words).map (fun word => toString word.toNat))),
    ("seed_source", toJson (if config.words.isSome then "explicit_word_vector" else "system_entropy")),
    ("reference_seed_law", toJson "uniform_joint_uint64_vector"),
    ("ensemble_bound_proved", Json.bool true), ("physical_source_law_proved", Json.bool false)]

def runConfig (config : Config) : IO UInt32 := do
  let observations ← match ← Input.readDataFile config.path with
    | .ok data => pure data
    | .error reason => throw (IO.userError reason)
  let matrices ← match prepare config.dimension observations with
    | .ok matrices => pure matrices
    | .error reason => throw (IO.userError reason)
  let truth := decide (matrices.A * matrices.B = matrices.C)
  let sourceConfig : Frontier.Config :=
    {command := .matrixCheck, path := config.path, words := config.words, json := config.json}
  let words ← Frontier.resolveWords sourceConfig (config.trials*config.dimension)
  IO.println (Frontier.render sourceConfig (report config matrices truth words))
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | ["certify", "--help"] | ["certify", "matrix-check", "--help"] => IO.println usage; return 0
  | "certify" :: "matrix-check" :: path :: rest =>
      match parseOptions {path := path} rest with
      | .error reason => IO.eprintln reason; return 2
      | .ok config =>
          try runConfig config
          catch error => IO.eprintln error.toString; return 1
  | "certify" :: _ => IO.eprintln usage; return 2
  | [] | ["--help"] | ["-h"] => IO.println (usage ++ "\n\n" ++ Anytime.usage ++ "\n\n" ++ Frontier.usage ++ "\n\n" ++ CLI.usage); return 0
  | _ => Anytime.run args

end Stochastic.CLI.Certify
