-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.SRKwise
public import Stochastic.Randomness.NativeEvenCache

@[expose] public section

/-! Higher-order anytime intervals for one executed polynomial stream.
Every complete source word is used, and the native Float loop uses the
same cached boundary proved in `NativeEven.cached_coverage`. -/

namespace Stochastic.CLI.Even

open Lean

structure Config where
  path : System.FilePath
  moment : Nat := 6
  samples : Nat := 1000
  delta : ℚ := 1/20
  epsilon : ℚ := 1/4
  rule : String := "precision"
  words : Option (List UInt64) := none
  json : Bool := false

def usage : String :=
  "provenchance anytime-even FILE [--moment 4|6|...|32] [--samples N] [--delta D] [--epsilon E] [--stop-rule precision|sign|horizon] [--seed-words random|W1,...] [--json]\n" ++
  "Defaults: moment 6, 1000 observations, error level 1/20, precision 1/4.\n" ++
  "Uses moment/2 complete entropy words and a degree-(moment-1) GF(2^32) polynomial.\n" ++
  "One forward Float sum uses cached dyadic boundaries and an a priori numerical allowance.\n" ++
  "The declared uniform joint key law bounds one event over every positive prefix."

def validate (config : Config) : Except String Config := do
  unless 4 ≤ config.moment && config.moment ≤ 32 && config.moment % 2 = 0 do
    throw "--moment must be even and in 4..32"
  unless 0 < config.samples && config.samples ≤ CLI.maxSamples do
    throw "--samples must be in 1..1000000"
  unless 0 < config.delta && config.delta < 1 do throw "--delta must be strictly between 0 and 1"
  unless 0 < config.epsilon do throw "--epsilon must be positive"
  unless config.rule = "precision" || config.rule = "sign" || config.rule = "horizon" do
    throw "--stop-rule must be precision, sign, or horizon"
  if let some words := config.words then
    unless words.length = config.moment/2 do throw s!"expected exactly {config.moment/2} seed words"
  return config

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--moment" :: text :: rest => do
      let moment ← CLI.parseNatural text "--moment"
      parseOptions {config with moment := moment} rest
  | "--samples" :: text :: rest => do
      let samples ← CLI.parseNatural text "--samples"
      parseOptions {config with samples := samples} rest
  | "--delta" :: text :: rest => do
      let delta ← CLI.parseTolerance text "--delta"
      parseOptions {config with delta := delta.value} rest
  | "--epsilon" :: text :: rest => do
      let epsilon ← CLI.parseTolerance text "--epsilon"
      parseOptions {config with epsilon := epsilon.value} rest
  | "--stop-rule" :: rule :: rest => parseOptions {config with rule := rule} rest
  | "--seed-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--seed-words" :: text :: rest => do
      let words ← Frontier.parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | option :: _ => .error s!"unknown or incomplete option: {option}"

def stoppingRule (config : Config) : NativeEven.Rule :=
  if config.rule = "precision" then .precision config.epsilon
  else if config.rule = "sign" then .sign else .horizon

def frontierConfig (config : Config) : Frontier.Config :=
  {command := .median,path := config.path,words := config.words,json := config.json}

def report (config : Config) (observations : Dataset Input.Number)
    (profile : Numeric.InputProfile observations.get) (plan : NativeEven.Plan profile config.samples)
    (words : EntropyVector.Words (config.moment/2)) : List (String × Json) :=
  let m := config.moment/2
  let J := NativeAnytime.epochCount config.samples
  let D := FiniteStitch.confidenceBudget J config.delta
  let result := NativeEven.runCached plan observations.nonempty m D (stoppingRule config) words
  let n := result.value.count
  let center := Numeric.IEEE.observed result.value.mean
  let statistical := EvenStitch.radius (NativeAnytime.statRange profile) m D n
  let numerical := NativeAnytime.numericalRadius profile n
  let bias := NativeEven.biasAllowance profile
  let radius := statistical+numerical+bias
  [
    ("schema_version",toJson (1 : Nat)),("version",toJson CLI.version),
    ("algorithm",toJson "native_anytime_even_v1"),
    ("generator",toJson "gf32_polynomial_complete_word_key"),
    ("seed_words",toJson ((List.ofFn words).map (fun word => toString word.toNat))),
    ("seed_source",toJson (if config.words.isSome then "explicit_word_vector" else "system_entropy")),
    ("reference_seed_law",toJson "uniform_joint_uint64_vector"),
    ("ensemble_bound_proved",Json.bool true),("physical_source_law_proved",Json.bool false),
    ("bound_applies_to_this_run",Json.bool false),
    ("seed_rejection_probability_exact",toJson "0"),
    ("word_count",toJson m),("key_bits",toJson (64*m)),
    ("polynomial_degree",toJson (config.moment-1)),
    ("independence_order",toJson config.moment),("maximal_moment",toJson config.moment),
    ("rows",toJson observations.values.size),("horizon",toJson config.samples),
    ("stop_rule",toJson config.rule),("precision_target_exact",toJson (toString config.epsilon)),
    ("requested_error_level_exact",toJson (toString config.delta)),
    ("epochs",toJson J),("epoch_budget_denominator",toJson (toString D)),
    ("statistical_coefficient_exact",toJson (toString (EvenStitch.coefficient m))),
    ("successful_error_probability_bound_exact",toJson (toString ((J : ℚ)/D))),
    ("known_represented_range_exact",toJson (toString profile.range)),
    ("input_conversion_allowance_exact",toJson (toString profile.conversion)),
    ("residue_bias_allowance_exact",toJson (toString bias)),
    ("outcome",toJson (if result.halted then "stopped" else "horizon")),
    ("samples_used",toJson n),("estimate_bits",toJson (toString result.value.mean.toBits.toNat)),
    ("estimate_exact",toJson (toString center)),
    ("statistical_radius_exact",toJson (toString statistical)),
    ("numerical_allowance_exact",toJson (toString numerical)),("radius_exact",toJson (toString radius)),
    ("vacuous_interval",Json.bool (decide (profile.range ≤ radius))),
    ("interval_lower_exact",toJson (toString (center-radius))),
    ("interval_upper_exact",toJson (toString (center+radius)))]

def runConfig (config : Config) : IO UInt32 := do
  let config ← match validate config with
    | .ok checked => pure checked
    | .error reason => throw (IO.userError reason)
  let observations ← match ← Input.readDataFile config.path with
    | .ok data => pure data
    | .error reason => throw (IO.userError reason)
  let profile ← match Frontier.preflight observations with
    | .ok profile => pure profile
    | .error reason => throw (IO.userError reason)
  let some plan := NativeEven.Plan.checked profile config.samples
    | throw (IO.userError "sample count or input range exceeds the finite native anytime plan")
  let words ← Frontier.resolveWords (frontierConfig config) (config.moment/2)
  IO.println (Frontier.render (frontierConfig config) (report config observations profile plan words))
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | "anytime-even" :: rest =>
      if rest.contains "--help" then IO.println usage; return 0
      match rest with
      | [] => IO.eprintln usage; return 2
      | path :: options =>
          match parseOptions {path := path} options with
          | .error reason => IO.eprintln reason; return 2
          | .ok config =>
              try runConfig config
              catch error => IO.eprintln error.toString; return 1
  | ["--help"] =>
      let status ← CLI.SRKwise.run args
      IO.println usage
      return status
  | other => CLI.SRKwise.run other

end Stochastic.CLI.Even
