-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Pixel.Domain
@[expose] public section
namespace Stochastic.PixelSmoothing
open MeasureTheory GaussianSmoothing ContinuousSampling
open scoped ENNReal

def runWords (trials : Nat) {n classes : Nat} (pixels : Fin n → UInt8) (sigma : PositiveParameter)
    (model : (Fin n → UInt8) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat)
    (words : EntropyVector.Words ((n+trials*n)*4)) : ChosenReport classes :=
  runChosenWords trials (center pixels) sigma (classifier model) level epsilon threshold fuel words

noncomputable def badCertificate {n classes : Nat} (pixels : Fin n → UInt8) (sigma : PositiveParameter)
    (model : (Fin n → UInt8) → Fin classes) : Set (ChosenReport classes) :=
  GaussianSmoothing.badCertificate (fun i => (center pixels i : ℝ)) (sigma.value : ℝ) (classifier model)

/-- The class is selected by an actual independent pilot and the returned
optional radius covers every real Euclidean perturbation of the image.
Pixel clamping and all half-integer ties belong to the deterministic model. -/
theorem words_false_certificate (trials : Nat) {n classes : Nat} (pixels : Fin n → UInt8)
    (sigma : PositiveParameter) (model : (Fin n → UInt8) → Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (positive : 0<level) (less_one : level<1) :
    (EntropyVector.seedProgram ((n+trials*n)*4)).law.toOuterMeasure
      ((runWords trials pixels sigma model level epsilon threshold fuel) ⁻¹' badCertificate pixels sigma model)≤
      ENNReal.ofReal (level : ℝ) :=
  chosen_words_false_certificate trials (center pixels) sigma (classifier model) level epsilon threshold fuel positive less_one

theorem source_false_certificate (trials : Nat) {n classes : Nat} (pixels : Fin n → UInt8)
    (sigma : PositiveParameter) (model : (Fin n → UInt8) → Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (positive : 0<level) (less_one : level<1)
    (source : PMF (EntropyVector.Words ((n+trials*n)*4))) (scale slack : ENNReal)
    (source_law : LawApproximation source (EntropyVector.seedProgram ((n+trials*n)*4)).law scale slack) :
    source.toOuterMeasure ((runWords trials pixels sigma model level epsilon threshold fuel) ⁻¹'
      badCertificate pixels sigma model)≤min 1 (scale*ENNReal.ofReal (level : ℝ)+slack) :=
  chosen_source_false_certificate trials (center pixels) sigma (classifier model) level epsilon threshold fuel
    positive less_one source scale slack source_law

/-- Image coordinates are exact eight-bit integers; no lossy Float center
conversion occurs. Invalid confidence, resource or scale profiles reject
before the pilot's first entropy read. -/
def fromPixelsSource (trials : Nat) {n classes : Nat} (pixels : Fin n → UInt8) (sigma : Float)
    (model : (Fin n → UInt8) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat)
    (readBytes : USize → IO ByteArray) : IO (ChosenReport classes) := do
  unless decide (0<level ∧ level<1 ∧ 0≤epsilon ∧ epsilon<1 ∧ 0<threshold ∧ fuel≤128 ∧
      n≤8192 ∧ trials≤100000 ∧ n+trials*n≤1000000) do
    throw (IO.userError "Invalid pixel smoothing confidence or resource profile")
  let some scale := PositiveParameter.fromFloat sigma
    | throw (IO.userError "Pixel smoothing requires a finite positive scale")
  chosenFromSource trials (center pixels) scale (classifier model) level epsilon threshold fuel readBytes

def fromPixelsSystem (trials : Nat) {n classes : Nat} (pixels : Fin n → UInt8) (sigma : Float)
    (model : (Fin n → UInt8) → Fin classes) (level epsilon threshold : ℚ) (fuel : Nat) : IO (ChosenReport classes) :=
  fromPixelsSource trials pixels sigma model level epsilon threshold fuel IO.getRandomBytes

end Stochastic.PixelSmoothing
