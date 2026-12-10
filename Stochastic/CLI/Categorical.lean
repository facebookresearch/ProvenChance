-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.CLI.SRVector
public import Stochastic.Sampling.CategoricalFloat
public import Stochastic.Sampling.CategoricalComposition
public import Stochastic.Sampling.CategoricalFullSemantics
public import Stochastic.Sampling.CategoricalPreparation
public import Stochastic.Sampling.CategoricalBatch

@[expose] public section
namespace Stochastic.CLI.Categorical
open Lean CategoricalDigits
open scoped BigOperators

structure Config where
  path : System.FilePath
  samples : Nat := 1000
  fuel : Option Nat := none
  words : Option (List UInt64) := none
  json : Bool := false

def usage : String :=
  "provenchance categorical FILE [--samples N] [--fuel N|--unbounded] [--source-words random|empty|W1,...] [--json]\n" ++
  "Each non-comment row is one decimal weight. The target uses its exact stored binary64 value.\n" ++
  "Weights must be finite and nonnegative, with positive exact total. Zero weights are allowed.\n" ++
  "The default unbounded DDG sampler terminates almost surely for the ideal IID fair-bit model.\n" ++
  "A deterministic distribution consumes no entropy. A fuelled draw retains an exhausted outcome.\n" ++
  "Unused buffered bits are reused. Source errors propagate. Recorded words describe a replay.\n" ++
  "Limits: 4096 weights, 4096 samples, 4096 bits per fuelled draw, 255 replay words, 16 MiB input."

def validate (config : Config) : Except String Config := do
  unless 0 < config.samples && config.samples ≤ 4096 do throw "--samples must be in 1..4096"
  if let some fuel := config.fuel then
    unless fuel ≤ 4096 do throw "--fuel must be in 0..4096"
  return config

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--samples" :: text :: rest => do
      let samples ← CLI.parseNatural text "--samples"
      parseOptions {config with samples := samples} rest
  | "--fuel" :: text :: rest => do
      let fuel ← CLI.parseNatural text "--fuel"
      parseOptions {config with fuel := some fuel} rest
  | "--unbounded" :: rest => parseOptions {config with fuel := none} rest
  | "--source-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--source-words" :: "empty" :: rest => parseOptions {config with words := some []} rest
  | "--source-words" :: text :: rest => do
      let words ← Frontier.parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | option :: _ => .error s!"unknown or incomplete categorical option: {option}"

structure Sample (M : Nat) where
  category : Option (Fin M)
  queries : Nat

structure Summary (M : Nat) where
  samples : Array (Sample M)
  buffer : BitProgram.Buffer
  queries : Nat
  accepted : Nat
  exhausted : Nat

/-- Both modes execute the cached DDG transitions and share the same buffer. -/
def draw {M : Nat} (data : Weights M) (fuel : Option Nat) (readBytes : USize → IO ByteArray)
    (buffer : BitProgram.Buffer) : IO ((Option (Fin M) × Nat) × BitProgram.Buffer) :=
  (CategoricalDigits.Weights.draw data fuel (BitProgram.systemBit readBytes)) buffer

def sampleMany {M : Nat} (data : Weights M) (count : Nat) (fuel : Option Nat)
    (readBytes : USize → IO ByteArray) : IO (Summary M) := do
  let (samples,buffer) ←
    (CategoricalDigits.Weights.sampleMany data count fuel (BitProgram.systemBit readBytes)) {}
  return {
    samples := samples.outputs.map (fun result => ⟨result.1,result.2⟩)
    buffer := buffer
    queries := samples.queries
    accepted := samples.accepted
    exhausted := samples.exhausted }

def probability {M : Nat} (data : Weights M) (i : Fin M) : ℚ :=
  (data.weights i:ℚ)/data.denominator

def boundedAtom {M : Nat} (data : Weights M) (fuel : Nat) (i : Fin M) : ℚ :=
  if ∀ j, data.weights j < data.denominator then
    (((2^fuel*data.weights i)/data.denominator:Nat):ℚ)/(2^fuel:Nat)
  else probability data i

def failureBound {M : Nat} (data : Weights M) (fuel : Nat) : ℚ :=
  if ∀ j, data.weights j < data.denominator then min 1 (((M-1:Nat):ℚ)/(2^fuel:Nat)) else 0

def exactFailure {M : Nat} (data : Weights M) (fuel : Nat) : ℚ :=
  if ∀ j, data.weights j < data.denominator then
    ((2^fuel-∑ i, (2^fuel*data.weights i)/data.denominator:Nat):ℚ)/(2^fuel:Nat)
  else 0

def sampleJson {M : Nat} (sample : Sample M) : Json := Json.mkObj [
  ("category",toJson (sample.category.map Fin.val)),("queries",toJson sample.queries)]

def report {M : Nat} {raw : Vector Float M} (config : Config) (prepared : FloatWeights raw)
    (summary : Summary M) : List (String × Json) :=
  let data := prepared.rational.cachedNormalized
  [("schema_version",toJson (1:Nat)),("version",toJson CLI.version),
   ("algorithm",toJson "categorical_binary64_ddg_v1"),("source_protocol",toJson "buffered_fair_bits_v1"),
   ("source_mode",toJson (if config.words.isSome then "recorded_words" else "system_entropy")),
   ("reference_source_law",toJson "infinite IID fair bits"),("physical_source_law_proved",toJson false),
   ("sampler_law_proved",toJson true),("termination_model",toJson "almost sure under reference source law"),
   ("unbounded_entropy_contract",toJson "H <= E[bits] < H+2"),
   ("input_float_bits",toJson (raw.toArray.map (fun x => toString x.toBits.toNat))),
   ("integer_weights",toJson ((Vector.ofFn data.weights).toArray.map toString)),
   ("integer_total",toJson (toString data.denominator)),
   ("target_probability_exact",toJson ((Vector.ofFn (probability data)).toArray.map toString)),
   ("query_budget",toJson config.fuel),
   ("accepted_atom_probability_exact",toJson (config.fuel.map (fun fuel =>
      (Vector.ofFn (boundedAtom data fuel)).toArray.map toString))),
   ("per_draw_failure_probability_bound_exact",toJson (config.fuel.map (fun fuel => toString (failureBound data fuel)))),
   ("per_draw_failure_probability_exact",toJson (config.fuel.map (fun fuel => toString (exactFailure data fuel)))),
   ("source_words",toJson (config.words.map (fun words => words.map (fun word => toString word.toNat)))),
   ("samples_requested",toJson config.samples),("accepted",toJson summary.accepted),
   ("fuel_exhaustions",toJson summary.exhausted),("consumed_bits",toJson summary.queries),
   ("consumed_words",toJson summary.buffer.requests),("results",toJson (summary.samples.map sampleJson)),
   ("buffer",Json.mkObj [("word_bits",toJson (toString summary.buffer.word.toNat)),
      ("offset",toJson summary.buffer.offset.val),("requests",toJson summary.buffer.requests)])]

def runConfig (config : Config) : IO UInt32 := do
  let config ← match validate config with
    | .ok checked => pure checked
    | .error error => throw (IO.userError error)
  let observations ← match ← Input.readDataFile config.path {maxRows := 4096,maxLines := 8192} with
    | .ok data => pure data
    | .error error => throw (IO.userError error)
  let raw := Vector.ofFn (fun i : Fin observations.values.size => observations.values[i.val].floating)
  let some prepared := FloatWeights.prepare raw
    | throw (IO.userError "categorical weights must be finite and nonnegative, with positive exact stored total")
  -- Preparation is complete before constructing or invoking the entropy reader.
  let readBytes ← match config.words with
    | none => pure IO.getRandomBytes
    | some words => do
        let tape := words.toArray
        let position ← IO.mkRef (0:Nat)
        pure (fun size => do
          unless size=8 do throw (IO.userError "categorical reader requested an invalid byte count")
          let index ← position.get
          if h : index < tape.size then
            position.set (index+1)
            return Entropy.encode tape[index]
          else throw (IO.userError "categorical replay word tape exhausted"))
  let summary ← sampleMany prepared.rational.cachedNormalized config.samples config.fuel readBytes
  let result := Json.mkObj (report config prepared summary)
  IO.println (if config.json then result.compress else result.pretty)
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | "categorical" :: rest =>
      if rest.contains "--help" then IO.println usage; return 0
      match rest with
      | [] => IO.eprintln usage; return 2
      | path :: options =>
          match parseOptions {path := path} options with
          | .error error => IO.eprintln error; return 2
          | .ok config =>
              try runConfig config
              catch error => IO.eprintln error.toString; return 1
  | ["--help"] =>
      let status ← CLI.SRVector.run args
      IO.println usage
      return status
  | _ => CLI.SRVector.run args

end Stochastic.CLI.Categorical
