-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.Sketch
public import Stochastic.Research.SRFixedVariance

@[expose] public section

/-! Execute the fixed-input binary64 SR counterexample. The exact rational
sum is rounded by FloatLib after each addition, using one complete source
word and the proved pairwise binary-field counter. -/

namespace Stochastic.CLI.SRounding

open Lean
open FloatLib.Floats.Formats.BinaryInterchange
open Numeric.SRIEEE

structure Config where
  blocks : Nat := 128
  words : Option (List UInt64) := none
  json : Bool := false

def maxBlocks : Nat := 16384

def usage : String :=
  "provenchance sr-counterexample [--blocks B] [--seed-words random|W] [--json]\n" ++
  "Start at 2^52 and repeat the fixed inputs [1/2,1/2,2^52,-2^52].\n" ++
  "Each exact rational addition is stochastically rounded to stored binary64 by FloatLib.\n" ++
  "A single complete UInt64 source word supplies a pairwise independent word stream.\n" ++
  "Under its uniform source law the accumulated error has mean -B/2,\n" ++
  "mean squared error (B^2+3B)/4, centered variance 3B/4,\n" ++
  "and probability at least max(1/3,B/(B+12)) of error at most -B/4.\n" ++
  "Blocks: 1..16384 (the library theorem covers up to 2^30).\n" ++
  "The source word, field coefficients and exact output are reported for replay."

def validate (config : Config) : Except String Config := do
  unless 0 < config.blocks && config.blocks ≤ maxBlocks do
    throw "--blocks must be in 1..16384"
  match config.words with
  | some words => unless words.length = 1 do throw "expected exactly 1 seed word"
  | none => pure ()
  return config

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--blocks" :: text :: rest => do
      let blocks ← CLI.parseNatural text "--blocks"
      parseOptions {config with blocks := blocks} rest
  | "--seed-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--seed-words" :: text :: rest => do
      let words ← Certify.parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | [option] => .error s!"unrecognized or incomplete option: {option}"
  | option :: _ => .error s!"unrecognized option: {option}"

def resolveWord (config : Config) : IO (EntropyVector.Words 1) := do
  match config.words with
  | none => EntropyVector.fromSystem 1
  | some [word] => return fun _ => word
  | some _ => throw (IO.userError "expected exactly 1 seed word")

def report (config : Config) (horizon : config.blocks ≤ 2^30) (words : EntropyVector.Words 1) :
    Except String (List (String × Json)) := do
  let output ← match SRFixedInput.evaluate horizon words with
    | some value => pure value
    | none => throw "binary64 SR returned a nonfinite result inside its proved range"
  let value ← match Model.toRat? output with
    | some value => pure value
    | none => throw "binary64 SR result has no finite rational value"
  let native := Float.ofModel (Model.toFloatModel output)
  let coefficients := BinaryGenerator.wordEquiv 1 words
  let exact : ℚ := (base : ℚ)+(config.blocks : ℚ)
  return [
    ("schema_version",toJson (1 : Nat)), ("version",toJson CLI.version),
    ("algorithm",toJson "fixed_input_binary64_sr_v1"),
    ("blocks",toJson config.blocks), ("additions",toJson (4*config.blocks)),
    ("input_block_exact",toJson (["1/2","1/2",toString base,toString (-(base : Int))] : List String)),
    ("initial_value_exact",toJson (toString base)), ("exact_result",toJson (toString exact)),
    ("result_bits",toJson (toString native.toBits.toNat)),
    ("result_exact",toJson (toString value)), ("error_exact",toJson (toString (value-exact))),
    ("ensemble_error_mean_exact",toJson (toString (-(config.blocks : ℚ)/2))),
    ("ensemble_mean_squared_error_lower_bound_exact",toJson (toString ((config.blocks : ℚ)^2/4))),
    ("ensemble_mean_squared_error_exact",toJson (toString (((config.blocks : ℚ)^2+3*(config.blocks : ℚ))/4))),
    ("ensemble_centered_variance_exact",toJson (toString (3*(config.blocks : ℚ)/4))),
    ("linear_loss_threshold_exact",toJson (toString (-(config.blocks : ℚ)/4))),
    ("linear_loss_probability_lower_bound_exact",toJson "1/3"),
    ("linear_loss_probability_cantelli_lower_bound_exact",toJson (toString ((config.blocks : ℚ)/((config.blocks : ℚ)+12)))),
    ("linear_loss_probability_sharp_lower_bound_exact",toJson (toString (max ((1 : ℚ)/3)
      ((config.blocks : ℚ)/((config.blocks : ℚ)+12))))),
    ("generator_protocol",toJson "scaled_affine_gf32_v1"),
    ("independence_order",toJson (2 : Nat)), ("source_bits",toJson (64 : Nat)),
    ("generator_coefficients",toJson ((List.ofFn coefficients).map (fun coefficient => toString coefficient.val))),
    ("seed_words",toJson ((List.ofFn words).map (fun word => toString word.toNat))),
    ("seed_source",toJson (if config.words.isSome then "explicit_word_vector" else "system_entropy")),
    ("reference_seed_law",toJson "uniform_joint_uint64_vector"),
    ("rounding_implementation",toJson "FloatLib.Policy.roundRatGeneralOfDenNeZero"),
    ("rounding_arithmetic",toJson "exact_rational_addition_then_binary64_stochastic_rounding"),
    ("numerical_failure_probability_exact",toJson "0"),
    ("seed_rejection_probability_exact",toJson "0"),
    ("ensemble_bound_proved",Json.bool true), ("physical_source_law_proved",Json.bool false)]

def runConfig (config : Config) : IO UInt32 := do
  if h : 0 < config.blocks ∧ config.blocks ≤ maxBlocks then
    have horizon : config.blocks ≤ 2^30 := h.2.trans (by decide : maxBlocks ≤ 2^30)
    let words ← resolveWord config
    let fields ← match report config horizon words with
      | .ok fields => pure fields
      | .error reason => throw (IO.userError reason)
    if config.json then IO.println (Json.mkObj fields).compress
    else IO.println (String.intercalate "\n" (fields.map fun (key,value) =>
      key ++ ": " ++ match value with
        | .str text => text
        | other => other.compress))
    return 0
  else throw (IO.userError "--blocks must be in 1..16384")

def run (args : List String) : IO UInt32 := do
  match args with
  | ["sr-counterexample","--help"] => IO.println usage; return 0
  | "sr-counterexample" :: rest =>
    match parseOptions {} rest with
    | .error reason => IO.eprintln reason; return 2
    | .ok config =>
      try runConfig config
      catch error => IO.eprintln error.toString; return 1
  | [] | ["--help"] | ["-h"] => IO.println (usage ++ "\n\n" ++ Sketch.usage ++ "\n\n" ++ Certify.usage ++ "\n\n" ++ Anytime.usage ++ "\n\n" ++ Frontier.usage ++ "\n\n" ++ CLI.usage); return 0
  | _ => Sketch.run args

end Stochastic.CLI.SRounding
