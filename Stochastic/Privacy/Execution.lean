-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Privacy.BoundedQuery
@[expose] public section

namespace Stochastic.Privacy
open scoped ENNReal

/-- Dataset length and epsilon are public mechanism parameters. Exact
decimal records are clipped internally before the mean is computed. -/
structure MeanParameters where
  size : Nat
  positive : 0 < size
  epsilon : PositiveParameter

def MeanParameters.scale (parameters : MeanParameters) : PositiveParameter :=
  ⟨1 / ((parameters.size : ℚ) * parameters.epsilon.value),
    div_pos (by norm_num) (mul_pos (by exact_mod_cast parameters.positive)
      parameters.epsilon.positive)⟩

theorem MeanParameters.privacy_epsilon (parameters : MeanParameters) :
    ((1 / (parameters.size : ℝ)) / (parameters.scale.value : ℝ)) =
      (parameters.epsilon.value : ℝ) := by
  have size : (parameters.size : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt parameters.positive)
  have epsilon : (parameters.epsilon.value : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt parameters.epsilon.positive)
  simp only [MeanParameters.scale, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast]
  field_simp

/-- The release consists only of the noisy Float. Neither exact query values
nor key words are part of this public return type. -/
def releaseMean (parameters : MeanParameters) (data : Fin parameters.size → ℚ)
    (words : EntropyVector.Words 4) : Float :=
  BoundedQuery.output data parameters.scale words

def releaseMeanFromReader {M : Type → Type} [Monad M]
    (parameters : MeanParameters) (data : Fin parameters.size → ℚ)
    (reader : USize → M ByteArray) (reject : String → M (EntropyVector.Words 4)) : M Float := do
  let words ← EntropyVector.fromReader 4 reader reject
  return releaseMean parameters data words

def releaseMeanFromSource (parameters : MeanParameters) (data : Fin parameters.size → ℚ)
    (reader : USize → IO ByteArray) : IO Float :=
  releaseMeanFromReader parameters data reader (fun reason => throw (IO.userError reason))

def releaseMeanFromOS (parameters : MeanParameters) (data : Fin parameters.size → ℚ) : IO Float :=
  releaseMeanFromSource parameters data
    (fun count => IO.FS.withFile "/dev/urandom" .read (fun handle => handle.read count))

theorem releaseMeanFromReader_encoded (parameters : MeanParameters) (data : Fin parameters.size → ℚ)
    (words : EntropyVector.Words 4) :
    releaseMeanFromReader (M := Except String) parameters data
      (fun _ => .ok (EntropyVector.encode words)) Except.error =
        .ok (releaseMean parameters data words) := by
  rw [releaseMeanFromReader, EntropyVector.fromReader_const 4 (by decide),
    EntropyVector.decode_encode]
  rfl

theorem releaseMean_law (parameters : MeanParameters) (data : Fin parameters.size → ℚ) :
    (EntropyVector.seedProgram 4).law.map (releaseMean parameters data) =
      (LocationScaleQuantile.totalProgram .laplace ⟨BoundedQuery.mean data, parameters.scale⟩).law :=
  (LocationScaleQuantile.totalProgram_law .laplace _).symm

/-- Binary64 differential privacy for the executed function under its exact
four-word reference law. The physical OS source is a separate assumption. -/
theorem releaseMean_privacy (parameters : MeanParameters)
    (left right : Fin parameters.size → ℚ) (adjacent : BoundedQuery.Adjacent left right)
    (s : Set Float) :
    ((EntropyVector.seedProgram 4).law.map (releaseMean parameters left)).toMeasure s ≤
      ENNReal.ofReal (Real.exp (parameters.epsilon.value : ℝ)) *
        ((EntropyVector.seedProgram 4).law.map (releaseMean parameters right)).toMeasure s +
      (1 + ENNReal.ofReal (Real.exp (parameters.epsilon.value : ℝ))) *
        ENNReal.ofReal (1 / 2^128) := by
  rw [releaseMean_law, releaseMean_law]
  have bound := BoundedQuery.mean_binary64_privacy parameters.positive left right adjacent parameters.scale s
  rw [parameters.privacy_epsilon] at bound
  exact bound

end Stochastic.Privacy
