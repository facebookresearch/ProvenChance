-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Input
public import Stochastic.Runtime
public import Stochastic.Formatting
public import Stochastic.SGD.FiniteSeed
public import Stochastic.Randomness.Entropy

@[expose] public section

/-! # Reproducible execution of the mean and quadratic SGD algorithms -/

namespace Stochastic.CLI

inductive Backend where
  | rational
  | floating
  | certified
  deriving Repr, BEq, DecidableEq

def Backend.label : Backend → String
  | .rational => "rational"
  | .floating => "float"
  | .certified => "certified"

inductive RNG where
  | finiteSeed
  | splitmix
  deriving Repr, BEq, DecidableEq

def RNG.label : RNG → String
  | .finiteSeed => "finite_seed_v1"
  | .splitmix => "splitmix64_rejection_v1"

inductive SeedSource where
  | fixed
  | systemEntropy
  deriving Repr, BEq, DecidableEq

def SeedSource.label : SeedSource → String
  | .fixed => "explicit_fixed_seed"
  | .systemEntropy => "system_entropy"

inductive Algorithm where
  | mean
  | sgd
  deriving Repr, BEq, DecidableEq

def Algorithm.label : Algorithm → String
  | .mean => "mean"
  | .sgd => "sgd"

structure Tolerance where
  value : ℚ
  positive : 0 < value

structure Config where
  path : System.FilePath
  samples : Nat := 1000
  positive : 0 < samples := by decide
  horizon : samples ≤ Seed64.prime := by decide
  seed : UInt64 := 42
  randomSeed : Bool := false
  seedSource : SeedSource := .fixed
  backend : Backend := .certified
  rng : RNG := .finiteSeed
  algorithm : Algorithm := .mean
  initial : Input.Number := ⟨0, 0.0⟩
  initialSpecified : Bool := false
  epsilon : Option Tolerance := none
  stopWithin : Option Tolerance := none
  jsonOutput : Bool := false

def maxSamples : Nat := 1000000

theorem maxSamples_le_prime : maxSamples ≤ Seed64.prime := by decide

def version : String := "0.4.0-rc.2"

def parseNatural (text label : String) : Except String Nat :=
  if text.length > 20 then .error s!"{label} exceeds the maximum of 20 digits"
  else match text.toNat? with
    | some n => .ok n
    | none => .error s!"{label} requires a natural number"

def usage : String :=
  "Usage: provenchance mean|sgd FILE [--samples N] [--seed N|random] [--backend float|rational|certified] [--rng finite-seed|splitmix] [--epsilon E] [--json]\n" ++
  "       provenchance sgd FILE [options] [--initial X] [--stop-within E]\n\n" ++
  "FILE contains one JSON decimal number per line; blank lines and # comment lines are allowed.\n" ++
  "Defaults: 1000 samples, seed 42, finite-seed sampling, certified arithmetic.\n" ++
  "Samples must be in 1..1000000; seeds must be in 0..18446744073709551615.\n" ++
  "--seed random reads eight system entropy bytes and reports the seed for replay.\n" ++
  "The OS entropy law is an external assumption; Lean does not promise cryptographic security.\n" ++
  "Files are limited to 16 MiB, 100000 observations, 200000 raw lines, and 4096 bytes per line.\n" ++
  "--json emits schema version 3; --version prints the program version.\n" ++
  "Every result reports its exact deviation from the data mean for the supplied seed.\n" ++
  "Float and certified arithmetic retain an exact shadow and report the actual error.\n" ++
  "Non-finite Float arithmetic returns the exact shadow; unsupported seed digits return the data mean.\n" ++
  "--stop-within uses the exact reference to stop SGD within E of the population mean;\n" ++
  "it reports timeout at the sample limit.\n" ++
  "--epsilon applies to fixed sample counts and cannot be combined with --stop-within.\n" ++
  "--epsilon bounds the actual finite-seed estimator under a uniform initial UInt64 seed,\n" ++
  "including residue bias and the returned value's arithmetic error. A fixed seed is deterministic.\n" ++
  "--rng splitmix replays the earlier stream and reports only the conservative probability bound 1."

def validate (config : Config) : Except String Config := do
  if config.samples > maxSamples then throw "--samples must be in 1..1000000"
  if config.algorithm == .mean && config.initialSpecified then
    throw "--initial is available only for sgd"
  if config.stopWithin.isSome then
    if config.algorithm != .sgd then throw "--stop-within is available only for sgd"
    if config.epsilon.isSome then
      throw "--epsilon requires a fixed sample count; it cannot accompany --stop-within"
  return config

def parseTolerance (text label : String) : Except String Tolerance := do
  let number ← (Input.parseNumber text).mapError (fun reason => s!"{label}: {reason}")
  if h : 0 < number.rational then return ⟨number.rational, h⟩
  else throw s!"{label} must be positive"

/-- Parse options while preserving a proof that the sample count is positive. -/
def parseOptions (config : Config) (args : List String) : Except String Config :=
  match args with
  | [] => validate config
  | "--samples" :: text :: rest => do
      let count ← parseNatural text "--samples"
      if h : 0 < count ∧ count ≤ maxSamples then
        parseOptions {config with samples := count, positive := h.1, horizon := h.2.trans maxSamples_le_prime} rest
      else
        throw "--samples must be in 1..1000000"
  | "--seed" :: "random" :: rest =>
      parseOptions {config with randomSeed := true, seedSource := .fixed} rest
  | "--seed" :: text :: rest => do
      let seed ← parseNatural text "--seed"
      if seed < UInt64.size then
        parseOptions {config with seed := seed.toUInt64, randomSeed := false, seedSource := .fixed} rest
      else
        throw "--seed must be in 0..18446744073709551615"
  | "--backend" :: "rational" :: rest => parseOptions {config with backend := .rational} rest
  | "--backend" :: "float" :: rest => parseOptions {config with backend := .floating} rest
  | "--backend" :: "certified" :: rest => parseOptions {config with backend := .certified} rest
  | "--rng" :: "finite-seed" :: rest => parseOptions {config with rng := .finiteSeed} rest
  | "--rng" :: "splitmix" :: rest => parseOptions {config with rng := .splitmix} rest
  | "--json" :: rest => parseOptions {config with jsonOutput := true} rest
  | "--backend" :: _ :: _ => .error "--backend must be float, rational, or certified"
  | "--rng" :: _ :: _ => .error "--rng must be finite-seed or splitmix"
  | "--epsilon" :: text :: rest => do
      let tolerance ← parseTolerance text "--epsilon"
      parseOptions {config with epsilon := some tolerance} rest
  | "--stop-within" :: text :: rest => do
      let tolerance ← parseTolerance text "--stop-within"
      parseOptions {config with stopWithin := some tolerance} rest
  | "--initial" :: text :: rest => do
      let initial ← (Input.parseNumber text).mapError (fun reason => s!"--initial: {reason}")
      parseOptions {config with initial := initial, initialSpecified := true} rest
  | ["--samples"] => .error "--samples requires a value"
  | ["--seed"] => .error "--seed requires a value"
  | ["--backend"] => .error "--backend requires a value"
  | ["--rng"] => .error "--rng requires a value"
  | ["--epsilon"] => .error "--epsilon requires a value"
  | ["--stop-within"] => .error "--stop-within requires a value"
  | ["--initial"] => .error "--initial requires a value"
  | option :: _ => .error s!"unrecognized option: {option}"

def parseArgs (args : List String) : Except String Config :=
  match args with
  | "mean" :: path :: rest => parseOptions {path := path} rest
  | "sgd" :: path :: rest => parseOptions {path := path, algorithm := .sgd} rest
  | _ => .error "expected: mean FILE or sgd FILE"

def samplingErrorMessage (error : SamplingError) : String :=
  match error with
  | .unsupportedBound n => s!"sampling range {n} exceeds the supported 64-bit range"
  | .exhausted n => s!"rejection sampling exhausted its attempt budget for range {n}"

def fixedProgram {α : Type*} (config : Config) (meanOps : MeanOps α)
    (gradientOps : GradientOps α) (data : Dataset α) (initial : α) : Program α :=
  match config.algorithm with
  | .mean => data.estimate meanOps config.samples config.positive
  | .sgd => SGD.estimate gradientOps config.samples data.values.size data.nonempty data.get initial

/-- The executed result retains a total exact interpretation and records every
fallback independently of stopping status. -/
structure Report where
  result : Numeric.Total
  stopping : Option (Nat × Bool) := none
  seedFallback : Bool := false
  numericalFallback : Bool := false
  samplingFallback : Bool := false
  samplingDiagnostic : Option String := none

def Report.estimate (report : Report) : String :=
  match report.result with
  | .exact value => toString value
  | .floating certificate => formatFloat certificate.value

def makeReport (config : Config) (result : Numeric.Total)
    (stopping : Option (Nat × Bool) := none) (seedFallback samplingFallback : Bool := false)
    (samplingDiagnostic : Option String := none) : Report :=
  let numericalFallback := match result with
    | .exact _ => config.backend != .rational && !seedFallback && !samplingFallback
    | .floating _ => false
  ⟨result, stopping, seedFallback, numericalFallback, samplingFallback, samplingDiagnostic⟩

/-- The functions used by the default CLI branch also appear in its probability
and reference theorems. Both native backends retain the same rational shadow. -/
def selectFixed {α : Type*} (backend : Backend) (algorithm : Algorithm)
    (meanReference sgdReference : α → ℚ) (meanNative sgdNative : α → Numeric.Total)
    (seed : α) : Numeric.Total :=
  match backend with
  | .rational => .exact (match algorithm with | .mean => meanReference seed | .sgd => sgdReference seed)
  | .floating | .certified => match algorithm with | .mean => meanNative seed | .sgd => sgdNative seed

def finiteFixed (config : Config) (observations : Dataset Input.Number) (seed : UInt64) : Numeric.Total :=
  selectFixed config.backend config.algorithm
    (FiniteMean.reference config.samples config.horizon observations.values.size observations.nonempty
      (fun i => (observations.get i).rational))
    (FiniteSGD.reference config.samples config.horizon observations.values.size observations.nonempty
      (fun i => (observations.get i).rational) config.initial.rational)
    (FiniteMean.evaluate config.samples config.horizon observations.values.size observations.nonempty observations.get)
    (FiniteSGD.evaluate config.samples config.horizon observations.values.size observations.nonempty observations.get config.initial) seed

def selectStopped {α : Type*} (backend : Backend) (reference : α → Stopped (Nat × ℚ))
    (native : α → FiniteSGD.StoppedResult) (seed : α) : FiniteSGD.StoppedResult :=
  match backend with
  | .rational =>
      let stopped := reference seed
      ⟨.exact stopped.value.2, stopped.steps, stopped.halted⟩
  | .floating | .certified => native seed

def finiteStopped (config : Config) (observations : Dataset Input.Number)
    (tolerance : ℚ) (seed : UInt64) : FiniteSGD.StoppedResult :=
  selectStopped config.backend
    (FiniteSGD.referenceUntil config.samples config.horizon observations.values.size observations.nonempty
      (fun i => (observations.get i).rational) config.initial.rational tolerance)
    (FiniteSGD.evaluateUntil config.samples config.horizon observations.values.size observations.nonempty
      observations.get config.initial tolerance) seed

/-- Legacy stream replay is total on valid data. Its report carries only the
unit probability bound; sampling failure returns the exact empirical mean. -/
def legacyReport (config : Config) (observations : Dataset Input.Number) : Report :=
  let generator : Generator := ⟨config.seed⟩
  let fallback (error : SamplingError) : Report :=
    makeReport config (.exact (rationalPopulationMean (fun i => (observations.get i).rational)))
      (if config.stopWithin.isSome then some (0, true) else none) false true
      (some (samplingErrorMessage error))
  match config.backend with
  | .rational =>
      let exact := Input.rationalData observations
      if let some tolerance := config.stopWithin then
        match (SGD.untilTolerance config.samples exact.values.size exact.nonempty exact.get
            config.initial.rational tolerance.value).run generator with
        | .error error => fallback error
        | .ok (stopped, _) => makeReport config (.exact stopped.value.2) (some (stopped.steps, stopped.halted))
      else
        match (fixedProgram config MeanOps.rational GradientOps.rational exact config.initial.rational).run
            generator with
        | .error error => fallback error
        | .ok (value, _) => makeReport config (.exact value)
  | .floating | .certified =>
      if let some tolerance := config.stopWithin then
        match (SGD.untilToleranceAudited config.samples observations.values.size observations.nonempty
            observations.get config.initial tolerance.value).run generator with
        | .error error => fallback error
        | .ok (stopped, _) => makeReport config (Numeric.total stopped.value.2)
            (some (stopped.steps, stopped.halted))
      else
        match (fixedProgram config MeanOps.audited GradientOps.audited observations config.initial).run
            generator with
        | .error error => fallback error
        | .ok (value, _) => makeReport config (Numeric.total value)

/-- Execute the finite seed protocol directly. Unsupported digits and
non-finite arithmetic are included in the returned algorithm, without retries
or conditioning on successful arithmetic. -/
def evaluateReport (config : Config) (observations : Dataset Input.Number) : Except String Report := do
  let _ ← validate config
  if config.randomSeed then
    throw "resolve the system entropy seed request with CLI.resolveSeed before pure evaluation"
  match config.rng with
  | .splitmix => return legacyReport config observations
  | .finiteSeed =>
      let seedFallback := (Seed64.extract config.seed).isNone
      if let some tolerance := config.stopWithin then
        let stopped := finiteStopped config observations tolerance.value config.seed
        return makeReport config stopped.result (some (stopped.steps, stopped.halted)) seedFallback
      else
        return makeReport config (finiteFixed config observations config.seed) none seedFallback

def evaluate (config : Config) (observations : Dataset Input.Number) : Except String String :=
  (evaluateReport config observations).map Report.estimate

/-- The report uses the same bound function as the finite-seed theorem. The
legacy protocol has the unit bound under every seed law. -/
def deviationBound (config : Config) (observations : Dataset Input.Number) (ε : ℚ) : ℚ :=
  if config.rng == .finiteSeed then
    FiniteMean.probabilityBound config.samples observations.values.size observations.nonempty
      (fun i => (observations.get i).rational) ε
  else 1

def timeoutBound (config : Config) (observations : Dataset Input.Number) (tolerance : ℚ) : ℚ :=
  if config.rng == .finiteSeed then
    FiniteSGD.timeoutBound config.samples observations.values.size observations.nonempty
      (fun i => (observations.get i).rational) tolerance
  else 1

/-- Lossless machine output describes the returned value and its exact,
seed-specific error. Probability fields identify their seed law and their
threshold, including residue bias and the actual arithmetic radius. -/
def reportFields (config : Config) (observations : Dataset Input.Number)
    (report : Report) : List (String × Lean.Json) :=
  let data : Fin observations.values.size → ℚ := fun i => (observations.get i).rational
  let center := rationalPopulationMean data
  let variance := rationalPopulationMean (fun i => (data i - center)^2)
  let weightedMean := Residue.mean Seed64.prime observations.values.size observations.nonempty data
  let weightedVariance := Residue.momentSum Seed64.prime observations.values.size observations.nonempty
    (fun i => (data i - weightedMean)^2) / (Seed64.prime : ℚ)
  let bias := if config.rng == .finiteSeed then |weightedMean - center| else 0
  let str (value : String) := Lean.Json.str value
  let status := if report.seedFallback then "seed_fallback" else if report.samplingFallback then
      "sampling_fallback" else match report.stopping with
        | none => "fixed"
        | some (_, halted) => if halted then "stopped" else "timeout"
  let used := if report.seedFallback || report.samplingFallback then 0 else
    report.stopping.elim config.samples Prod.fst
  let fields := [
    ("schema_version", Lean.toJson (3 : Nat)),
    ("program_version", str version),
    ("observations", Lean.toJson observations.values.size),
    ("samples", Lean.toJson config.samples),
    ("samples_used", Lean.toJson used),
    ("status", str status),
    ("seed", str (toString config.seed.toNat)),
    ("seed_source", str config.seedSource.label),
    ("backend", str config.backend.label),
    ("algorithm", str config.algorithm.label),
    ("rng_protocol", str config.rng.label),
    ("probability_model", str (if config.rng == .finiteSeed then "uniform_uint64_seed" else "arbitrary_seed_law")),
    ("probability_assumption", str (if config.rng == .finiteSeed then
      if config.seedSource == .systemEntropy then
        "uniform joint law of the delivered eight entropy bytes; the OS entropy distribution and successful-delivery law are external assumptions"
      else "uniform initial UInt64 seed; the supplied fixed seed is deterministic"
      else "unit bound valid under every seed law")),
    ("probability_bound_basis", str (if config.rng == .finiteSeed then
      "pairwise_independence_with_residue_bias" else "unit_bound")),
    ("probability_bound_target", str (if config.stopWithin.isSome then "reference_timeout" else "returned_value")),
    ("ensemble_bound_proved", Lean.Json.bool (config.rng == .finiteSeed)),
    ("seed_fallback", Lean.Json.bool report.seedFallback),
    ("numerical_fallback", Lean.Json.bool report.numericalFallback),
    ("sampling_fallback", Lean.Json.bool report.samplingFallback),
    (if config.algorithm == .mean then "sample_mean" else "sgd_estimate", str report.estimate),
    ("population_mean_exact", str (toString center)),
    ("population_variance_exact", str (toString variance)),
    ("reference_estimate_exact", str (toString report.result.reference)),
    ("returned_value_exact", str (toString report.result.represented)),
    ("arithmetic_error_exact", str (toString report.result.radius)),
    ("deterministic_deviation_exact", str (toString (report.result.targetError center)))]
  let fields := fields ++ (if config.rng == .finiteSeed then [
    ("residue_mean_exact", str (toString weightedMean)),
    ("residue_variance_exact", str (toString weightedVariance)),
    ("residue_bias_exact", str (toString bias))] else [])
  let fields := fields ++ (if config.algorithm == .sgd then [
    ("initial_exact", str (toString config.initial.rational)),
    ("initial_float", str (formatFloat config.initial.floating))] else [])
  let fields := fields ++ match report.result with
    | .exact _ => [("result_encoding", str "rational")]
    | .floating certificate => [
      ("result_encoding", str "float64"),
      ("float_bits", str (toString certificate.value.toBits.toNat)),
      ("represented_float_exact", str (toString certificate.represented))]
  let fields := fields ++ match report.samplingDiagnostic with
    | none => []
    | some reason => [("sampling_diagnostic", str reason)]
  let fields := fields ++ match report.stopping with
    | none => []
    | some (_, halted) => [("stopping_halted", Lean.Json.bool halted)]
  let fields := fields ++ match config.stopWithin with
    | none => []
    | some tolerance => [
      ("stopping_tolerance_exact", str (toString tolerance.value)),
      ("returned_stopping_threshold_exact", str (toString (tolerance.value + report.result.radius))),
      ("timeout_probability_bound_exact", str (toString (timeoutBound config observations tolerance.value)))]
  fields ++ match config.epsilon with
    | none => []
    | some epsilon => [
      ("epsilon_exact", str (toString epsilon.value)),
      ("reference_deviation_threshold_exact", str (toString (epsilon.value + bias))),
      ("deviation_threshold_exact", str (toString (epsilon.value + bias + report.result.radius))),
      ("deviation_probability_bound_exact", str (toString (deviationBound config observations epsilon.value)))]

def renderReport (config : Config) (observations : Dataset Input.Number) (report : Report) : String :=
  let fields := reportFields config observations report
  if config.jsonOutput then (Lean.Json.mkObj fields).compress
  else String.intercalate "\n" (fields.map fun (key, value) =>
    key ++ ": " ++ match value with
    | .str text => text
    | other => other.compress)

/-- Resolve an explicit entropy request once. The returned configuration
contains the actual seed and supports deterministic replay. IO failures and
invalid byte lengths propagate rather than falling back to seed 42. -/
def resolveSeed (config : Config) : IO Config := do
  if config.randomSeed then
    let seed ← Entropy.fromSystem
    return {config with seed := seed, randomSeed := false, seedSource := .systemEntropy}
  else return config

/-- Run the parsed program and report exact population statistics. -/
def runConfig (config : Config) : IO UInt32 := do
  match validate config with
  | .error reason =>
      IO.eprintln reason
      return 2
  | .ok _ => pure ()
  match ← Input.readDataFile config.path with
  | .error reason =>
      IO.eprintln reason
      return 2
  | .ok observations =>
      let config ← resolveSeed config
      match evaluateReport config observations with
      | .error reason =>
          IO.eprintln reason
          return 1
      | .ok report =>
          IO.println (renderReport config observations report)
          return 0

def run (args : List String) : IO UInt32 := do
  if args == ["--version"] then
    IO.println s!"provenchance {version} (Lean 4.36.0)"
    return 0
  if args.isEmpty || args == ["--help"] || args == ["-h"] ||
      args == ["mean", "--help"] || args == ["sgd", "--help"] then
    IO.println usage
    return 0
  match parseArgs args with
  | .error reason =>
      IO.eprintln reason
      IO.eprintln usage
      return 2
  | .ok config =>
      try runConfig config
      catch error =>
        IO.eprintln error.toString
        return 1

end Stochastic.CLI
