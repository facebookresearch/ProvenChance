-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.ChosenSource
@[expose] public section
namespace GaussianChosenTamperPositive
open Stochastic Stochastic.GaussianSmoothing ContinuousSampling
open scoped ENNReal

def center : Fin 0 → ℚ := Fin.elim0
def sigma : PositiveParameter := ⟨1,by decide⟩
def classifier : (Fin 0 → Float) → Fin 2 := fun _ => 1
def source : EntropyVector.Words ((0+0*0)*4) := Fin.elim0

theorem actual_result : runChosenWords 0 center sigma classifier (1/20) (1/4) (1/2) 12 source=
    (⟨1,report 0 0 sigma (1/20) (1/4) (1/2) 12 0⟩ : ChosenReport 2) := by
  unfold runChosenWords Algorithm.replay chosenAlgorithm
  simp only [GaussianVector.algorithm,countAlgorithm,Algorithm.map,Algorithm.bind,
    Algorithm.runChunks,Option.get_some]
  rfl

theorem actual_label : (runChosenWords 0 center sigma classifier (1/20) (1/4) (1/2) 12 source).label=1 := by
  rw [actual_result]

theorem actual_queries : (1 : Nat)+0*1=1 := rfl
theorem actual_bytes : ((1 : Nat)+0*1)*4*8=32 := rfl

theorem actual_conditional_mass :
    conditionalLaw 0 center sigma classifier 1 (1/20) (1/4) (1/2) 12
      (⟨1,report 0 0 sigma (1/20) (1/4) (1/2) 12 0⟩ : ChosenReport 2)=1 := by
  unfold conditionalLaw
  rw [BinomialTrials.program,Program.law_pure,PMF.pure_map]
  change (PMF.pure (⟨1,report 0 0 sigma (1/20) (1/4) (1/2) 12 0⟩ : ChosenReport 2))
    (⟨1,report 0 0 sigma (1/20) (1/4) (1/2) 12 0⟩ : ChosenReport 2)=1
  exact PMF.pure_apply_self _

end GaussianChosenTamperPositive
