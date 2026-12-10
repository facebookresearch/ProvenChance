-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BoundedIEEE.Config
public import Stochastic.Numeric.FloatCountable
public import Stochastic.Sampling.PartialCompletion
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.BoundedIEEESampler
open MeasureTheory ProbabilityTheory PartialCDFSearch
open scoped ENNReal NNReal

def nativeTicket (cfg : Config) (ticket : Fin (2^256)) : Option Float :=
  (ticketOutput cfg ticket).map Numeric.IEEESigned.native

def nativeOutput (cfg : Config) (source : EntropyVector.Words 4) : Option Float :=
  (wordsOutput cfg source).map Numeric.IEEESigned.native

def nativeProgram (cfg : Config) : Program (Option Float) :=
  (program cfg).map (Option.map Numeric.IEEESigned.native)

theorem nativeProgram_law (cfg : Config) :
    (nativeProgram cfg).law = (EntropyVector.seedProgram 4).law.map (nativeOutput cfg) := by
  rw [nativeProgram,Program.law_map,program,Program.law_map,PMF.map_comp]
  rfl

theorem native_success_finite (cfg : Config) (source : EntropyVector.Words 4) (value : Float)
    (hv : nativeOutput cfg source = some value) : value.isFinite = true := by
  cases hi : wordsOutput cfg source with
  | none =>
    simp only [nativeOutput,hi,Option.map_none] at hv
    cases hv
  | some i =>
    simp only [nativeOutput,hi,Option.map_some,Option.some.injEq] at hv
    rw [← hv]
    exact Numeric.IEEESigned.native_finite i

theorem native_uniform_law (cfg : Config) : (nativeProgram cfg).law.toMeasure =
    Probability.uniformUnit.measure.map
      (fun u => nativeTicket cfg (UnitUniform.index (2^256) (by positivity) u)) := by
  rw [nativeProgram,Program.law_map,← PMF.toMeasure_map _ _ (Measurable.of_discrete),program_law,
    gatedImplementation_law,Measure.map_map (Measurable.of_discrete) (by fun_prop)]
  with_unfolding_all rfl

theorem native_failure_two_pow128 (cfg : Config) :
    (nativeProgram cfg).law.toMeasure {none} ≤ ENNReal.ofReal (1/2^128) := by
  rw [nativeProgram,Program.law_map,← PMF.toMeasure_map _ _ (Measurable.of_discrete),
    Measure.map_apply (Measurable.of_discrete) (MeasurableSet.singleton none)]
  have he : (Option.map Numeric.IEEESigned.native) ⁻¹' ({none} : Set (Option Float)) =
      ({none} : Set (Option (Fin cells))) := by
    ext value
    cases value <;> simp
  rw [he]
  exact failure_two_pow128 cfg

def fallback : Float := Float.ofBits 0

def totalOutput (cfg : Config) (source : EntropyVector.Words 4) : Float :=
  PartialRoundLaw.complete fallback (nativeOutput cfg source)

def totalProgram (cfg : Config) : Program Float :=
  (nativeProgram cfg).map (PartialRoundLaw.complete fallback)

theorem fallback_finite : fallback.isFinite = true := by with_unfolding_all decide

theorem totalOutput_finite (cfg : Config) (source : EntropyVector.Words 4) :
    (totalOutput cfg source).isFinite = true := by
  cases hi : nativeOutput cfg source with
  | none =>
    simp only [totalOutput,hi,PartialRoundLaw.complete,Option.getD_none]
    exact fallback_finite
  | some value =>
    simp only [totalOutput,hi,PartialRoundLaw.complete,Option.getD_some]
    exact native_success_finite cfg source value hi

theorem totalProgram_law (cfg : Config) :
    (totalProgram cfg).law = (EntropyVector.seedProgram 4).law.map (totalOutput cfg) := by
  rw [totalProgram,Program.law_map,nativeProgram_law,PMF.map_comp]
  rfl

theorem total_law (cfg : Config) (s : Set Float) :
    (totalProgram cfg).law.toMeasure s =
      ((nativeProgram cfg).law.toMeasure.map (PartialRoundLaw.complete fallback)) s := by
  rw [totalProgram,Program.law_map,← PMF.toMeasure_map _ _ (Measurable.of_discrete)]

def sampleFromReader {M : Type → Type} [Monad M] (cfg : Config) (readBytes : USize → M ByteArray)
    (reject : String → M (EntropyVector.Words 4)) : M Float := do
  return totalOutput cfg (← EntropyVector.fromReader 4 readBytes reject)

def sampleFromSource (cfg : Config) (readBytes : USize → IO ByteArray) : IO Float :=
  sampleFromReader cfg readBytes (fun reason => throw (IO.userError reason))

theorem sampleFromReader_const (cfg : Config) (bytes : ByteArray) :
    sampleFromReader (M := Except String) cfg (fun _ => .ok bytes) Except.error =
      (EntropyVector.decode 4 bytes).map (totalOutput cfg) := by
  simp only [sampleFromReader,EntropyVector.fromReader_const 4 (by decide)]
  cases EntropyVector.decode 4 bytes <;> rfl

def sample (cfg : Config) : IO Float := sampleFromSource cfg IO.getRandomBytes

end Stochastic.BoundedIEEESampler
