-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.SGD.FiniteSeed
public import Lean.Data.Json

@[expose] public section

namespace StochasticTools.FiniteWitness

open Lean Stochastic

structure Step where
  counter : Nat
  index : Nat
  row : Nat
  value : Input.Number

def numberJson (value : Input.Number) : Json := Json.mkObj [
  ("reference", toJson (toString value.rational)),
  ("float_bits", toJson (toString value.floating.toBits.toNat))]

def stepJson (step : Step) : Json := Json.mkObj [
  ("counter", toJson step.counter), ("index", toJson step.index), ("row", toJson step.row),
  ("value", numberJson step.value)]

def outputBits : Numeric.Total → Option UInt64
  | .exact _ => none
  | .floating certificate => some certificate.value.toBits

/-- Record chronological additions independently of the estimator's recursive
fold. Each recorded addition and counter will later receive a kernel proof. -/
def record {p m : Nat} [Fact p.Prime] (hm : 0 < m) (data : Fin m → Input.Number)
    (pair : Fin p × Fin p) : (n k : Nat) → k + n ≤ p → Input.Number → List Step × Input.Number
  | 0, _k, _hk, initial => ([], initial)
  | n + 1, k, hk, initial =>
      let index := PairwiseGenerator.index pair ⟨k, by omega⟩
      let row := Residue.row m hm index.val
      let value := MeanOps.audited.add initial (data row)
      let (rest, final) := record hm data pair n (k + 1) (by omega) value
      (⟨k, index.val, row.val, value⟩ :: rest, final)

def recordSGD {p m : Nat} [Fact p.Prime] (hm : 0 < m) (data : Fin m → Input.Number)
    (pair : Fin p × Fin p) : (n k : Nat) → k + n ≤ p → Nat × Input.Number → List Step × Input.Number
  | 0, _k, _hk, initial => ([], initial.2)
  | n + 1, k, hk, initial =>
      let index := PairwiseGenerator.index pair ⟨k, by omega⟩
      let next := SGD.step GradientOps.audited (Residue.expand hm data) initial index
      let (rest, final) := recordSGD hm data pair n (k + 1) (by omega) next
      (⟨k, index.val, index.val % m, next.2⟩ :: rest, final)

inductive Algorithm where
  | mean
  | sgd

def Algorithm.label : Algorithm → String
  | .mean => "mean"
  | .sgd => "sgd"

def trace (algorithm : Algorithm) (input : System.FilePath) (samples seedText initialText : String)
    (destination : System.FilePath) : IO Unit := do
  let some n := samples.toNat? | throw (IO.userError "witness sample count must be a natural number")
  let some seed := seedText.toNat? | throw (IO.userError "witness seed must be a natural number")
  unless seed < UInt64.size do throw (IO.userError "witness seed exceeds the 64-bit range")
  let initial ← match Input.parseNumber initialText with
    | .ok number => pure number
    | .error reason => throw (IO.userError reason)
  if hn : 0 < n ∧ n ≤ 4096 then
    let loaded ← Input.readDataFile input
    let observations ← match loaded with
      | .ok data => pure data
      | .error reason => throw (IO.userError reason)
    unless observations.values.size ≤ 4096 do throw (IO.userError "witness supports at most 4096 input rows")
    have hnp : n ≤ Seed64.prime := hn.2.trans (by decide)
    let seed := UInt64.ofNat seed
    let (word, next) := Generator.next ⟨seed⟩
    let pair := Seed64.extract seed
    let (states, finalNumber, expected) : List Step × Option Input.Number × Numeric.Total := match pair with
      | none =>
          let center := rationalPopulationMean (fun i => (observations.get i).rational)
          ([], none, Numeric.Total.exact center)
      | some pair =>
          match algorithm with
          | .mean =>
              let (states, sum) := record observations.nonempty observations.get pair n 0
                (by simpa only [Nat.zero_add] using hnp) MeanOps.audited.zero
              let final := MeanOps.audited.divideByNat sum n
              (states, some final, Numeric.total final)
          | .sgd =>
              let (states, final) := recordSGD observations.nonempty observations.get pair n 0
                (by simpa only [Nat.zero_add] using hnp) (0, initial)
              (states, some final, Numeric.total final)
    let actual := match algorithm with
      | .mean => FiniteMean.evaluate n hnp observations.values.size observations.nonempty observations.get seed
      | .sgd => FiniteSGD.evaluate n hnp observations.values.size observations.nonempty observations.get initial seed
    unless actual.reference = expected.reference && actual.represented = expected.represented &&
        actual.radius = expected.radius && outputBits actual = outputBits expected do
      throw (IO.userError "chronological recording disagrees with the finite-seed estimator")
    let report := Json.mkObj [
      ("schema_version", toJson (1 : Nat)), ("rng_protocol", toJson "finite_seed_v1"),
      ("algorithm", toJson algorithm.label),
      ("samples", toJson n), ("seed", toJson (toString seed.toNat)),
      ("first_word", toJson (toString word.toNat)),
      ("next_generator_state", toJson (toString next.state.toNat)),
      ("extract_pair", toJson (pair.map (fun pair => [toString pair.1.val, toString pair.2.val]))),
      ("input_float_bits", toJson (observations.values.map (fun x => toString x.floating.toBits.toNat))),
      ("input_rationals", toJson (observations.values.map (fun x => toString x.rational))),
      ("initial", numberJson (match algorithm with | .mean => MeanOps.audited.zero | .sgd => initial)),
      ("states", toJson (states.map stepJson)),
      ("final_number", toJson (finalNumber.map numberJson)),
      ("output_bits", toJson ((outputBits actual).map (fun word => toString word.toNat))),
      ("reference", toJson (toString actual.reference)),
      ("represented", toJson (toString actual.represented)),
      ("radius", toJson (toString actual.radius)),
      ("native_runner_agreement", toJson true)]
    IO.FS.writeFile destination (report.pretty ++ "\n")
  else
    throw (IO.userError "execution witnesses support 1 through 4096 samples")

def meanTrace (input : System.FilePath) (samples seedText : String) (destination : System.FilePath) : IO Unit :=
  trace .mean input samples seedText "0" destination

def sgdTrace (input : System.FilePath) (samples seedText initialText : String)
    (destination : System.FilePath) : IO Unit := trace .sgd input samples seedText initialText destination

end StochasticTools.FiniteWitness
