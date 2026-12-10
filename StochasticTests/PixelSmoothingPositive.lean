-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Pixel.Smoothing
@[expose] public section
namespace PixelTamperPositive
open Stochastic Stochastic.PixelSmoothing Stochastic.GaussianSmoothing Stochastic.ContinuousSampling
open scoped ENNReal

def pixels : Fin 0 → UInt8 := Fin.elim0
def sigma : PositiveParameter := ⟨1,by decide⟩
def model : (Fin 0 → UInt8) → Fin 2 := fun _ => 1
def source : EntropyVector.Words 0 := Fin.elim0

theorem actual_pixel : quantize (128 : ℚ)=(128 : UInt8) := quantize_pixel (128 : UInt8)

theorem actual_bytes (words : EntropyVector.Words 4) : (EntropyVector.encode words).size=32 :=
  EntropyVector.encode_size words

theorem actual_chunks (words : EntropyVector.Words 4) : (EntropyVector.encode words).size/32=1 := by
  rw [actual_bytes]

theorem actual_result : runWords 0 pixels sigma model (1/20) (1/4) (1/2) 12 source=
    (⟨1,report 0 0 sigma (1/20) (1/4) (1/2) 12 0⟩ : ChosenReport 2) := by
  unfold runWords runChosenWords Algorithm.replay chosenAlgorithm
  simp only [GaussianVector.algorithm,countAlgorithm,Algorithm.map,Algorithm.bind,
    Algorithm.runChunks,Option.get_some]
  rfl

theorem actual_mass : ((EntropyVector.seedProgram 0).law.map
    (runWords 0 pixels sigma model (1/20) (1/4) (1/2) 12))
      (⟨1,report 0 0 sigma (1/20) (1/4) (1/2) 12 0⟩ : ChosenReport 2)=1 := by
  rw [EntropyVector.seedProgram,Program.iid,Program.law_pure,PMF.pure_map]
  change (PMF.pure (runWords 0 pixels sigma model (1/20) (1/4) (1/2) 12 source))
    (⟨1,report 0 0 sigma (1/20) (1/4) (1/2) 12 0⟩ : ChosenReport 2)=1
  rw [actual_result]
  exact PMF.pure_apply_self _

end PixelTamperPositive
