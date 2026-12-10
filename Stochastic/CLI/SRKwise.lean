-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.SRounding
public import Stochastic.Research.SRGeneralOrderOne

@[expose] public section

/-! Execute the general k-wise fixed-input SR counterexample with a complete
source vector, exact per-operation rounding, and replayable source words. -/

namespace Stochastic.CLI.SRKwise

open Lean
open FloatLib.Floats.Formats.BinaryInterchange
open Numeric.SRIEEE Numeric.SRBlock

structure Config where
  blocks : Nat := 128
  order : Nat := 4
  words : Option (List UInt64) := none
  json : Bool := false

def coefficientCount (config : Config) : Nat := config.blocks*(config.order+1)
def sourceCount (config : Config) : Nat := (coefficientCount config+1)/2

def varianceExact (config : Config) : ℚ :=
  if config.order = 1 then (config.blocks : ℚ)
  else (config.blocks : ℚ)*((config.order : ℚ)+1)/4

def meanSquaredErrorExact (config : Config) : ℚ :=
  (config.blocks : ℚ)^2/4+varianceExact config

def cantelliExact (config : Config) : ℚ :=
  (config.blocks : ℚ)^2/((config.blocks : ℚ)^2+16*varianceExact config)

def fourthMomentExact (config : Config) : Option ℚ :=
  if config.order = 1 then some (3*(config.blocks : ℚ)^2-2*(config.blocks : ℚ))
  else if 4 ≤ config.order then
    some ((3*((config.blocks : ℚ)*((config.order : ℚ)+1))^2-
      2*(config.blocks : ℚ)*((config.order : ℚ)+1))/16)
  else none

def fourthProbabilityExact (config : Config) : Option ℚ :=
  (fourthMomentExact config).map (fun moment => 1-moment/((config.blocks : ℚ)/4)^4)

def sharpProbabilityExact (config : Config) : ℚ :=
  max ((1 : ℚ)/(2*(config.order : ℚ)+3))
    (max (cantelliExact config) ((fourthProbabilityExact config).getD 0))

def rationalOptionJson (value : Option ℚ) : Json :=
  match value with
  | some value => toJson (toString value)
  | none => Json.null

theorem sourceCount_sufficient (config : Config) : coefficientCount config ≤ sourceCount config*2 := by
  unfold sourceCount
  omega

def usage : String :=
  "provenchance sr-kwise-counterexample [--blocks B] [--order K] [--seed-words random|W0,W1,...] [--json]\n" ++
  "Start at 2^52; each fixed input block has K copies of 1/2, then 2^52 and -2^52.\n" ++
  "FloatLib stochastically rounds each exact rational addition to stored binary64.\n" ++
  "XOR completion of K+1 complete source digits per block gives K-wise uniform words.\n" ++
  "The mean executed error is -B/2 for even K and B/2 for odd K; MSE is at least B^2/4.\n" ++
  "The report includes exact variance and MSE, a Cantelli bound, and a fourth-moment bound for K=1 or K>=4.\n" ++
  "Its directional error is at least B/4 with probability at least the maximum of the proved bounds.\n" ++
  "The reference law is a uniform complete UInt64 vector, not a physical-source theorem.\n" ++
  "B: 1..4096; K: 1..64; B*(K+1) <= 8192. Source words: ceil(B*(K+1)/2)."

def validate (config : Config) : Except String Config := do
  unless 0 < config.blocks && config.blocks ≤ 4096 do throw "--blocks must be in 1..4096"
  unless 0 < config.order && config.order ≤ 64 do throw "--order must be in 1..64"
  unless coefficientCount config ≤ 8192 do throw "B*(K+1) must be at most 8192"
  match config.words with
  | some words => unless words.length = sourceCount config do
      throw s!"expected exactly {sourceCount config} seed words"
  | none => pure ()
  return config

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--blocks" :: text :: rest => do
      let blocks ← CLI.parseNatural text "--blocks"
      parseOptions {config with blocks := blocks} rest
  | "--order" :: text :: rest => do
      let order ← CLI.parseNatural text "--order"
      parseOptions {config with order := order} rest
  | "--seed-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--seed-words" :: text :: rest => do
      let words ← Certify.parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | [option] => .error s!"unrecognized or incomplete option: {option}"
  | option :: _ => .error s!"unrecognized option: {option}"

def resolveWords (config : Config) : IO (EntropyVector.Words (sourceCount config)) := do
  match config.words with
  | none => EntropyVector.fromSystem (sourceCount config)
  | some words =>
    let array := words.toArray
    if h : array.size = sourceCount config then
      return fun i => array[i.val]'(by rw [h]; exact i.isLt)
    else throw (IO.userError s!"expected exactly {sourceCount config} seed words")

def report (config : Config) (horizon : 2*coefficientCount config+config.order+4 < base)
    (words : EntropyVector.Words (sourceCount config)) : Except String (List (String × Json)) := do
  let bound := sourceCount_sufficient config
  let output ← match SRGeneralInput.evaluate bound horizon words with
    | some value => pure value
    | none => throw "binary64 SR returned a nonfinite result inside its proved range"
  let value ← match Model.toRat? output with
    | some value => pure value
    | none => throw "binary64 SR result has no finite rational value"
  let native := Float.ofModel (Model.toFloatModel output)
  let exact : ℚ := (base : ℚ)+(config.blocks : ℚ)*(config.order : ℚ)/2
  let sign : ℚ := (biasSign config.order : Int)
  return [
    ("schema_version",toJson (1 : Nat)), ("version",toJson CLI.version),
    ("algorithm",toJson "fixed_input_kwise_binary64_sr_v1"),
    ("blocks",toJson config.blocks), ("additions",toJson ((config.order+2)*config.blocks)),
    ("half_addends_per_block",toJson config.order),
    ("input_block_exact",toJson ((List.replicate config.order "1/2")++[toString base,toString (-(base : Int))])),
    ("initial_value_exact",toJson (toString base)), ("exact_result",toJson (toString exact)),
    ("result_bits",toJson (toString native.toBits.toNat)),
    ("result_exact",toJson (toString value)), ("error_exact",toJson (toString (value-exact))),
    ("ensemble_error_mean_exact",toJson (toString (sign*(config.blocks : ℚ)/2))),
    ("ensemble_mean_squared_error_lower_bound_exact",toJson (toString ((config.blocks : ℚ)^2/4))),
    ("ensemble_centered_variance_exact",toJson (toString (varianceExact config))),
    ("ensemble_mean_squared_error_exact",toJson (toString (meanSquaredErrorExact config))),
    ("ensemble_centered_fourth_moment_exact",rationalOptionJson (fourthMomentExact config)),
    ("linear_loss_direction",toJson (if config.order%2 = 0 then "negative" else "positive")),
    ("linear_loss_threshold_exact",toJson (toString ((config.blocks : ℚ)/4))),
    ("linear_loss_probability_lower_bound_exact",toJson (toString ((1 : ℚ)/(2*(config.order : ℚ)+3)))),
    ("linear_loss_probability_cantelli_lower_bound_exact",toJson (toString (cantelliExact config))),
    ("linear_loss_probability_fourth_lower_bound_exact",rationalOptionJson (fourthProbabilityExact config)),
    ("linear_loss_probability_sharp_lower_bound_exact",toJson (toString (sharpProbabilityExact config))),
    ("generator_protocol",toJson "block_xor_completion_gf32_v1"),
    ("source_codec",toJson "splitmix64_digits_v1"),
    ("independence_order",toJson config.order), ("source_bits",toJson (64*sourceCount config)),
    ("source_word_count",toJson (sourceCount config)),
    ("source_codec_digits",toJson ((List.ofFn (BinaryGenerator.wordEquiv (sourceCount config) words)).map
      (fun value => toString value.val))),
    ("generator_coefficient_count",toJson (coefficientCount config)),
    ("unused_source_digits",toJson (sourceCount config*2-coefficientCount config)),
    ("seed_words",toJson ((List.ofFn words).map (fun word => toString word.toNat))),
    ("seed_source",toJson (if config.words.isSome then "explicit_word_vector" else "system_entropy")),
    ("reference_seed_law",toJson "uniform_joint_uint64_vector"),
    ("rounding_implementation",toJson "FloatLib.Policy.roundRatGeneralOfDenNeZero"),
    ("rounding_arithmetic",toJson "exact_rational_addition_then_binary64_stochastic_rounding"),
    ("numerical_failure_probability_exact",toJson "0"),
    ("seed_rejection_probability_exact",toJson "0"),
    ("ensemble_bound_proved",Json.bool true), ("physical_source_law_proved",Json.bool false)]

def runConfig (config : Config) : IO UInt32 := do
  if h : coefficientCount config ≤ 8192 ∧ config.order ≤ 64 then
    have horizon : 2*coefficientCount config+config.order+4 < base := by
      change 2*coefficientCount config+config.order+4 < 4503599627370496
      omega
    let words ← resolveWords config
    let fields ← match report config horizon words with
      | .ok fields => pure fields
      | .error reason => throw (IO.userError reason)
    if config.json then IO.println (Json.mkObj fields).compress
    else IO.println (String.intercalate "\n" (fields.map fun (key,value) =>
      key ++ ": " ++ match value with
        | .str text => text
        | other => other.compress))
    return 0
  else throw (IO.userError "SR source or arithmetic budget exceeded")

def run (args : List String) : IO UInt32 := do
  match args with
  | ["sr-kwise-counterexample","--help"] => IO.println usage; return 0
  | "sr-kwise-counterexample" :: rest =>
    match parseOptions {} rest with
    | .error reason => IO.eprintln reason; return 2
    | .ok config =>
      try runConfig config
      catch error => IO.eprintln error.toString; return 1
  | [] | ["--help"] | ["-h"] => IO.println (usage ++ "\n"); SRounding.run args
  | _ => SRounding.run args

end Stochastic.CLI.SRKwise
