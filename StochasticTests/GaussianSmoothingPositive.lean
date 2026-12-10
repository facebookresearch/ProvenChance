-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Certificate
@[expose] public section
namespace GaussianTamperPositive
open Stochastic Stochastic.GaussianSmoothing ContinuousSampling
open scoped ENNReal

def center : Fin 0 → ℚ := Fin.elim0

def sigma : PositiveParameter := ⟨1,by decide⟩

def classifier : (Fin 0 → Float) → Fin 2 := fun _ => 1

def source : EntropyVector.Words ((0*0)*4) := Fin.elim0

theorem actual_count : runCountWords 0 center sigma classifier 1 source=0 := by
  unfold runCountWords Algorithm.replay
  simp only [countAlgorithm,Algorithm.runChunks,Option.get_some]

theorem actual_accepted : (reportWords 0 center sigma classifier 1 (1/20) (1/4) (1/2) 12 source).accepted=false := by
  rw [reportWords,actual_count]
  change (radiusGate 0 (1/4) (1/2) && decide ((ClopperPearson.interval 0 0 (1/20) 12).upper≤1/4))=false
  have upper : (ClopperPearson.interval 0 0 (1/20) 12).upper=1 := by
    simp only [ClopperPearson.interval,lt_self_iff_false,↓reduceIte]
  rw [upper]
  norm_num

theorem actual_queries : (0 : Nat)*0=0 := rfl

theorem actual_bytes : ((0 : Nat)*0)*4*8=0 := rfl

theorem actual_class_law : nativeClassLaw center sigma classifier=PMF.pure (1 : Fin 2) := by
  unfold nativeClassLaw
  rw [GaussianVector.algorithm,Algorithm.compile,Program.law_pure,PMF.pure_map]
  rfl

theorem actual_class_mass : nativeClassLaw center sigma classifier (1 : Fin 2)=1 := by
  rw [actual_class_law,PMF.pure_apply_self]

end GaussianTamperPositive
