-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.Frontier
public import Stochastic.Randomness.NativeStopping
public import Stochastic.Randomness.NativeFourth

@[expose] public section

/-! A single-stream, data-dependent native mean application. Every positive
prefix is covered by one stitched bound. Parsing and numerical preflight
finish before the one entropy request. No population statistic is evaluated. -/

namespace Stochastic.CLI.Anytime

open Lean

structure Config where
  path : System.FilePath
  order : NativeAnytime.Order := .fourWise
  fourthMoment : Bool := false
  samples : Nat := 1000
  delta : ℚ := 1/20
  epsilon : ℚ := 1/4
  rule : String := "precision"
  words : Option (List UInt64) := none
  json : Bool := false

def usage : String :=
  "provenchance anytime FILE [--independence pairwise|four-wise] [--moment 2|4] [--samples N] [--delta D] [--epsilon E] [--stop-rule precision|sign|horizon] [--seed-words random|W1[,W2]] [--json]\n" ++
  "Defaults: four-wise, 1000 observations, error level 1/20, precision 1/4.\n" ++
  "One forward Float sum stops at the first eligible prefix or the finite horizon.\n" ++
  "The interval covers every positive prefix simultaneously; no checkpoint list is needed.\n" ++
  "Pairwise uses one source word; four-wise uses two. Both decode once.\n" ++
  "Moment four requires four-wise independence and uses a fourth-root confidence budget.\n" ++
  "Numerical preflight validates every count before requesting entropy.\n" ++
  "Bounds concern the uniform joint word law. OS source uniformity is an external premise.\n" ++
  "Explicit words give deterministic replay. Seed rejection is an inconclusive outcome."

def validate (config : Config) : Except String Config := do
  unless 0 < config.samples && config.samples ≤ CLI.maxSamples do
    throw "--samples must be in 1..1000000"
  unless 0 < config.delta && config.delta < 1 do throw "--delta must be strictly between 0 and 1"
  unless 0 < config.epsilon do throw "--epsilon must be positive"
  if config.fourthMoment then
    unless decide (config.order = .fourWise) do throw "--moment 4 requires --independence four-wise"
  return config

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--samples" :: text :: rest => do
      let n ← CLI.parseNatural text "--samples"
      parseOptions {config with samples := n} rest
  | "--delta" :: text :: rest => do
      let value ← CLI.parseTolerance text "--delta"
      parseOptions {config with delta := value.value} rest
  | "--epsilon" :: text :: rest => do
      let value ← CLI.parseTolerance text "--epsilon"
      parseOptions {config with epsilon := value.value} rest
  | "--independence" :: "pairwise" :: rest =>
      parseOptions {config with order := .pairwise} rest
  | "--independence" :: "four-wise" :: rest =>
      parseOptions {config with order := .fourWise} rest
  | "--independence" :: _ :: _ => throw "--independence must be pairwise or four-wise"
  | "--moment" :: "2" :: rest => parseOptions {config with fourthMoment := false} rest
  | "--moment" :: "4" :: rest => parseOptions {config with fourthMoment := true} rest
  | "--moment" :: _ :: _ => throw "--moment must be 2 or 4"
  | "--stop-rule" :: text :: rest => do
      unless text == "precision" || text == "sign" || text == "horizon" do
        throw "--stop-rule must be precision, sign, or horizon"
      parseOptions {config with rule := text} rest
  | "--seed-words" :: "random" :: rest => parseOptions {config with words := none} rest
  | "--seed-words" :: text :: rest => do
      let words ← Frontier.parseWords text
      parseOptions {config with words := some words} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | [option] => .error s!"unrecognized or incomplete option: {option}"
  | option :: _ => .error s!"unrecognized option: {option}"

def stoppingRule (config : Config) : NativeAnytime.Rule :=
  if config.rule == "precision" then .precision config.epsilon
  else if config.rule == "sign" then .sign
  else .horizon

def frontierConfig (config : Config) : Frontier.Config :=
  {command := .median, path := config.path, words := config.words, json := config.json}

def maximalMoment (config : Config) : Nat :=
  match config.order with
  | .pairwise => 2
  | .fourWise => if config.fourthMoment then 4 else 2

def statisticalRadius {m : Nat} {input : Fin m → Input.Number} (config : Config)
    (profile : Numeric.InputProfile input) (D n : Nat) : ℚ :=
  if maximalMoment config = 4 then FourthStitch.radius (NativeAnytime.statRange profile) D n
  else FiniteStitch.radius config.order (NativeAnytime.statRange profile) D n

def runMethod {m : Nat} {input : Fin m → Input.Number} {profile : Numeric.InputProfile input} {N : Nat}
    (plan : NativeAnytime.Plan profile N) (hm : 0 < m) (D : Nat) (rule : NativeAnytime.Rule)
    (order : NativeAnytime.Order) (fourth : Bool) :
    EntropyVector.Words (NativeAnytime.words order) → Option (Stopped NativeAnytime.State) :=
  match order with
  | .pairwise => NativeAnytime.seededRun .pairwise plan hm D rule
  | .fourWise => if fourth then NativeFourth.seededRun plan hm D rule
    else NativeAnytime.seededRun .fourWise plan hm D rule

def report (config : Config) (observations : Dataset Input.Number)
    (profile : Numeric.InputProfile observations.get) (plan : NativeAnytime.Plan profile config.samples)
    (words : EntropyVector.Words (NativeAnytime.words config.order)) : List (String × Json) := Id.run do
  let J := NativeAnytime.epochCount config.samples
  let D := FiniteStitch.confidenceBudget J config.delta
  let common := Frontier.commonFields (frontierConfig config) words ++ [
    ("algorithm", toJson (if maximalMoment config = 4 then "native_anytime_fourth_v1" else "native_anytime_v1")),
    ("rows", toJson observations.values.size),
    ("independence_order", toJson (match config.order with | .pairwise => (2 : Nat) | .fourWise => 4)),
    ("maximal_moment", toJson (maximalMoment config)),
    ("horizon", toJson config.samples), ("stop_rule", toJson config.rule),
    ("precision_target_exact", toJson (toString config.epsilon)),
    ("requested_error_level_exact", toJson (toString config.delta)),
    ("epochs", toJson J), ("epoch_budget_denominator", toJson (toString D)),
    ("successful_error_probability_bound_exact", toJson (toString ((J : ℚ)/D))),
    ("known_represented_range_exact", toJson (toString profile.range)),
    ("input_conversion_allowance_exact", toJson (toString profile.conversion)),
    ("residue_bias_allowance_exact", toJson (toString (NativeAnytime.biasAllowance profile)))]
  match runMethod plan observations.nonempty D (stoppingRule config) config.order config.fourthMoment words with
  | none => return common ++ [("outcome", toJson "seed_rejected")]
  | some result =>
      let n := result.value.count
      let center := Numeric.IEEE.observed result.value.mean
      let radius := statisticalRadius config profile D n+NativeAnytime.numericalRadius profile n+
        NativeAnytime.biasAllowance profile
      let outcome := if result.halted then "stopped" else "horizon"
      return common ++ [
        ("outcome", toJson outcome), ("samples_used", toJson n),
        ("estimate_bits", toJson (toString result.value.mean.toBits.toNat)),
        ("estimate_exact", toJson (toString center)),
        ("statistical_radius_exact", toJson (toString (statisticalRadius config profile D n))),
        ("numerical_allowance_exact", toJson (toString (NativeAnytime.numericalRadius profile n))),
        ("radius_exact", toJson (toString radius)),
        ("vacuous_interval", Json.bool (decide (profile.range ≤ radius))),
        ("interval_lower_exact", toJson (toString (center-radius))),
        ("interval_upper_exact", toJson (toString (center+radius)))]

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
  let some plan := NativeAnytime.Plan.checked profile config.samples
    | throw (IO.userError "sample count or input range exceeds the finite native anytime plan")
  let words ← Frontier.resolveWords (frontierConfig config) (NativeAnytime.words config.order)
  IO.println (Frontier.render (frontierConfig config) (report config observations profile plan words))
  return 0

def run (args : List String) : IO UInt32 := do
  match args with
  | ["anytime", "--help"] => IO.println usage; return 0
  | "anytime" :: path :: rest =>
      match parseOptions {path := path} rest with
      | .error reason => IO.eprintln reason; return 2
      | .ok config =>
          try runConfig config
          catch error => IO.eprintln error.toString; return 1
  | ["anytime"] => IO.eprintln usage; return 2
  | [] | ["--help"] | ["-h"] =>
      IO.println (usage ++ "\n\n" ++ Frontier.usage ++ "\n\n" ++ CLI.usage)
      return 0
  | _ => Frontier.run args

end Stochastic.CLI.Anytime
