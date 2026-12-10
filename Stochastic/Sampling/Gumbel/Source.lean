-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Bounds
public import Stochastic.Sampling.Gumbel.RequestedBytes
public import Stochastic.Randomness.LawApproxAbsolute
@[expose] public section
namespace Stochastic.GumbelMidpoint
open Set MeasureTheory
open scoped ENNReal

def Profile.runBytes {n : Nat} (profile : Profile n) (bytes : ByteArray) : Except String (Fin (n+1)) :=
  (EntropyVector.decode (n+1) bytes).map (execute profile.scaled)

theorem Profile.runBytes_encode {n : Nat} (profile : Profile n) (words : EntropyVector.Words (n+1)) :
    profile.runBytes (EntropyVector.encode words)=.ok (execute profile.scaled words) := by
  rw [Profile.runBytes,EntropyVector.decode_encode]
  rfl

/-- One complete request supplies one independent word per score. Profile
validation precedes this function; decoding rejects short or long responses. -/
def Profile.fromSource {n : Nat} (profile : Profile n) (readBytes : USize → IO ByteArray) : IO (Fin (n+1)) := do
  let bytes ← readBytes profile.requestedBytes
  match profile.runBytes bytes with
  | .ok label => return label
  | .error reason => throw (IO.userError reason)

def fromStoredSource {n : Nat} (logits : Fin (n+1) → Float) (temperature : Float)
    (readBytes : USize → IO ByteArray) : IO (Fin (n+1)) := do
  match prepare logits temperature with
  | .error reason => throw (IO.userError reason)
  | .ok profile => profile.fromSource readBytes

def fromStoredSystem {n : Nat} (logits : Fin (n+1) → Float) (temperature : Float) : IO (Fin (n+1)) :=
  fromStoredSource logits temperature IO.getRandomBytes

/-- Array entry point for stored model logits, rejecting an empty vocabulary
before entropy. The returned Nat is the selected original array index. -/
def fromArraySource (logits : Array Float) (temperature : Float)
    (readBytes : USize → IO ByteArray) : IO Nat := do
  if nonempty : 0<logits.size then
    let label ← fromStoredSource (n := logits.size-1)
      (fun i => logits[i.val]'(by have bound := i.isLt; omega)) temperature readBytes
    return label.val
  else throw (IO.userError "Gumbel vocabulary must be nonempty")

def fromArraySystem (logits : Array Float) (temperature : Float) : IO Nat :=
  fromArraySource logits temperature IO.getRandomBytes

noncomputable def Profile.sourceLaw {n : Nat} (profile : Profile n)
    (source : PMF (EntropyVector.Bytes (n+1))) : PMF (Fin (n+1)) :=
  source.map (fun bytes => execute profile.scaled (EntropyVector.wordEquiv (n+1) bytes))

theorem Profile.uniform_source_law {n : Nat} (profile : Profile n) :
    profile.sourceLaw (EntropyVector.byteProgram (n+1)).law=(kernel profile.scaled).law := by
  have same : kernel profile.scaled=(EntropyVector.seedProgram (n+1)).map (execute profile.scaled) := rfl
  rw [same,Program.law_map,Profile.sourceLaw,← EntropyVector.uniform_seed_law,PMF.map_comp]
  rfl

theorem Profile.source_event_bound {n : Nat} (profile : Profile n)
    (source : PMF (EntropyVector.Bytes (n+1))) (slack : ℝ) (nonnegative : 0≤slack)
    (approximation : LawApproximation source (EntropyVector.byteProgram (n+1)).law 1 (ENNReal.ofReal slack))
    (labels : Set (Fin (n+1))) :
    |(profile.sourceLaw source).toMeasure.real labels-
      ((Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose).real labels|≤
      min 1 ((errorBudget profile.scaled : ℝ)+slack) := by
  have mapped : LawApproximation (profile.sourceLaw source) (kernel profile.scaled).law 1 (ENNReal.ofReal slack) := by
    rw [← profile.uniform_source_law]
    exact approximation.map (fun bytes => execute profile.scaled (EntropyVector.wordEquiv (n+1) bytes))
  have source_bound := LawApproximation.real_event_absolute slack nonnegative mapped labels (MeasurableSet.of_discrete)
  have kernel_bound := profile.output_event_bound labels
  apply le_min
  · have left := measureReal_le_one (μ := (profile.sourceLaw source).toMeasure) (s := labels)
    have right := measureReal_le_one (μ := (Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose) (s := labels)
    have left_nonnegative := measureReal_nonneg (μ := (profile.sourceLaw source).toMeasure) (s := labels)
    have right_nonnegative := measureReal_nonneg (μ := (Measure.pi (fun i => GumbelIdeal.score (Numeric.IEEE.real (profile.scaled i)))).map OrderedArgmax.choose) (s := labels)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact (abs_sub_le _ ((kernel profile.scaled).law.toMeasure.real labels) _).trans
      ((add_le_add source_bound kernel_bound).trans (by linarith))

end Stochastic.GumbelMidpoint
