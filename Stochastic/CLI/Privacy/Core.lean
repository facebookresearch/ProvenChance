-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Privacy.RationalBudget
public import Stochastic.Input
@[expose] public section

namespace Stochastic.CLI.Privacy
open Lean

structure Config where
  path : System.FilePath
  size : Nat := 0
  epsilon : ℚ := 1
  json : Bool := false

def usage : String :=
  "provenchance dp-laplace FILE --size N [--epsilon DECIMAL] [--json]\n" ++
  "Release one binary64 noisy clipped mean. N and epsilon are public parameters.\n" ++
  "Each non-comment row is an exact JSON decimal; values are clipped to [0,1].\n" ++
  "Exactly N rows are required before entropy is read. Limits: N in 1..4096, epsilon in (0,64].\n" ++
  "The release uses one checked 32-byte read from /dev/urandom. Source errors fail the command.\n" ++
  "The privacy theorem uses the exact uniform joint four-word reference law.\n" ++
  "Output includes only the noisy value and public mechanism parameters; there is no replay or seed option."

def validate (config : Config) : Except String Config := do
  unless 0 < config.size && config.size ≤ 4096 do throw "--size must be in 1..4096"
  unless 0 < config.epsilon && config.epsilon ≤ 64 do throw "--epsilon must be in (0,64]"
  return config

def parsePublicNatural (text label : String) : Except String Nat :=
  if text.length > 20 then .error s!"{label} exceeds the maximum of 20 digits"
  else match text.toNat? with
    | some n => .ok n
    | none => .error s!"{label} requires a natural number"

def parseOptions (config : Config) : List String → Except String Config
  | [] => validate config
  | "--size" :: text :: rest => do
      let size ← parsePublicNatural text "--size"
      parseOptions {config with size := size} rest
  | "--epsilon" :: text :: rest => do
      let number ← Input.parseNumber text
      parseOptions {config with epsilon := number.rational} rest
  | "--json" :: rest => parseOptions {config with json := true} rest
  | _ :: _ => .error "unknown or incomplete dp-laplace option"

/-- This formatter has no argument for private input records, the exact query,
entropy words or a reader buffer. Every field is public or a function of the
single released Float, so it introduces no additional observation. -/
def report (parameters : Stochastic.Privacy.MeanParameters) (output : Float) : Json := Json.mkObj [
  ("schema_version", toJson (1 : Nat)),
  ("algorithm", toJson "dp_laplace_clipped_mean_binary64_v1"),
  ("research_revision", toJson "2026-12-14"),
  ("public_size", toJson parameters.size),
  ("epsilon_exact", toJson (toString parameters.epsilon.value)),
  ("scale_exact", toJson (toString parameters.scale.value)),
  ("delta_bound_exact", toJson (toString (Stochastic.Privacy.deltaBound parameters.epsilon.value))),
  ("delta_bound_formula", toJson "(1+3^ceil(epsilon))/2^128"),
  ("delta_formula", toJson "(1+exp(epsilon))*2^-128"),
  ("output_bits", toJson (toString output.toBits.toNat)),
  ("output", toJson (toString output)),
  ("output_finite", toJson output.isFinite),
  ("source_protocol", toJson "os_random_device_256_v1"),
  ("reference_source_law", toJson "uniform joint 256 bits"),
  ("physical_source_law_proved", toJson false),
  ("entropy_bytes", toJson (32 : Nat)),
  ("report_privacy_theorem", toJson "Stochastic.CLI.Privacy.report_privacy"),
  ("privacy_theorem", toJson "Stochastic.Privacy.releaseMean_privacy_rational")]

/-- The entire JSON observation has the same privacy bound as the released
Float. This includes its bit pattern, display string and finiteness flag. -/
theorem report_privacy (parameters : Stochastic.Privacy.MeanParameters)
    (left right : Fin parameters.size → ℚ)
    (adjacent : Stochastic.Privacy.BoundedQuery.Adjacent left right) (s : Set Json) :
    (((EntropyVector.seedProgram 4).law.map
      (Stochastic.Privacy.releaseMean parameters left)).map (report parameters)).toOuterMeasure s ≤
      ENNReal.ofReal (Real.exp (parameters.epsilon.value : ℝ)) *
        (((EntropyVector.seedProgram 4).law.map
          (Stochastic.Privacy.releaseMean parameters right)).map (report parameters)).toOuterMeasure s +
      ENNReal.ofReal (Stochastic.Privacy.deltaBound parameters.epsilon.value : ℝ) := by
  have bound := Stochastic.Privacy.releaseMean_privacy_rational parameters left right adjacent
    ((report parameters) ⁻¹' s)
  simpa only [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply] using bound

def runConfig (config : Config) : IO UInt32 := do
  let config ← match validate config with
    | .ok checked => pure checked
    | .error _ => throw (IO.userError "invalid public privacy parameters")
  let data ← match ← Input.readDataFile config.path {maxRows := 4096, maxLines := 8192} with
    | .ok data => pure data
    | .error _ => throw (IO.userError "invalid private dataset")
  if positive : 0 < config.size then
    if epsilonPositive : 0 < config.epsilon then
      if length : data.values.size = config.size then
        let parameters : Stochastic.Privacy.MeanParameters :=
          ⟨config.size, positive, ⟨config.epsilon, epsilonPositive⟩⟩
        let records : Fin parameters.size → ℚ := fun i =>
          data.values[i.val]'(by rw [length]; exact i.isLt) |>.rational
        let output ← Stochastic.Privacy.releaseMeanFromOS parameters records
        let result := report parameters output
        IO.println (if config.json then result.compress else result.pretty)
        return 0
      else throw (IO.userError "private dataset does not match the public size")
    else throw (IO.userError "invalid public privacy parameters")
  else throw (IO.userError "invalid public privacy parameters")

def runCommand (args : List String) : IO UInt32 := do
  if args.contains "--help" then IO.println usage; return 0
  match args with
  | [] => IO.eprintln usage; return 2
  | path :: options =>
      match parseOptions {path := path} options with
      | .error error => IO.eprintln error; return 2
      | .ok config =>
          try runConfig config
          catch _ => IO.eprintln "dp-laplace could not release a result"; return 1

end Stochastic.CLI.Privacy
