-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Verification.Machine
public import Lean.Data.Json

@[expose] public section

namespace StochasticTools.Witness

open Lean Stochastic
open Stochastic.Verification.Machine

def record {m : Nat} (hm : 0 < m) (data : Fin m → Float) (attempts : Nat) :
    List (Instruction m) → State → Except Error (List State × State)
  | [], state => .ok ([], state)
  | instruction :: code, state => do
      let next ← step hm data attempts instruction state
      let (states, final) ← record hm data attempts code next
      return (next :: states, final)

def stateJson (state : State) : Json := Json.mkObj [
  ("stack_bits", toJson (state.stack.map (fun x => toString x.toBits.toNat))),
  ("generator_state", toJson (toString state.generator.state.toNat))]

/-- Record an actual native execution, then compare it to the existing runner.
The companion Python tool turns every recorded transition into an independently
checked Lean proof, so native execution alone is never treated as evidence. -/
def meanTrace (input : System.FilePath) (samples seedText : String)
    (destination : System.FilePath) : IO Unit := do
  let some n := samples.toNat? | throw (IO.userError "witness sample count must be a natural number")
  let some seed := seedText.toNat? | throw (IO.userError "witness seed must be a natural number")
  unless seed < UInt64.size do throw (IO.userError "witness seed exceeds the 64-bit range")
  if hn : 0 < n ∧ n ≤ 64 then
    let loaded ← Input.readDataFile input
    let observations ← match loaded with
      | .ok data => pure data
      | .error reason => throw (IO.userError reason)
    let data := Input.floatingData observations
    let generator : Generator := ⟨UInt64.ofNat seed⟩
    let source := meanSource data.values.size n
    let code := compile source
    let initial : State := ⟨[], generator⟩
    let .ok (states, final) := record data.nonempty data.get 128 code initial
      | throw (IO.userError "native witness execution failed during sampling")
    unless states.all finiteState do throw (IO.userError "execution witness requires finite IEEE states")
    let [value] := final.stack | throw (IO.userError "execution witness did not finish with one result")
    let .ok (estimate, next) := (data.estimate MeanOps.floating n hn.1).run generator
      | throw (IO.userError "existing mean runner failed during witness generation")
    unless estimate.toBits = value.toBits && next.state = final.generator.state do
      throw (IO.userError "compiled source and existing mean runner disagree")
    let report := Json.mkObj [
      ("schema_version", toJson (1 : Nat)),
      ("lean_model", toJson "Lean 4.36.0 Float.Model; finite values"),
      ("algorithm", toJson "streaming sample mean"),
      ("generator", toJson "SplitMix64"),
      ("rejection_attempt_limit", toJson (128 : Nat)),
      ("samples", toJson n), ("seed", toJson (toString seed)),
      ("input_float_bits", toJson (data.values.map (fun x => toString x.toBits.toNat))),
      ("input_rationals", toJson (observations.values.map (fun x => toString x.rational))),
      ("initial", stateJson initial), ("states", toJson (states.map stateJson)),
      ("final", stateJson final), ("output_bits", toJson (toString value.toBits.toNat)),
      ("native_runner_agreement", toJson true)]
    IO.FS.writeFile destination (report.pretty ++ "\n")
  else
    throw (IO.userError "execution witnesses support 1 through 64 samples; the native estimator supports larger runs")

end StochasticTools.Witness
