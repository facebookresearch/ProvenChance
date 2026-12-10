-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Source
@[expose] public section
namespace GumbelTamperPositive
open Stochastic Stochastic.GumbelMidpoint
open scoped ENNReal

theorem actual_label (values : Fin 1 → Float) (words : EntropyVector.Words 1) :
    (execute values words).val=0 := congrArg Fin.val (Fin.eq_zero _)

theorem actual_bytes (words : EntropyVector.Words 1) : (EntropyVector.encode words).size=8 :=
  EntropyVector.encode_size words

theorem actual_word_cost (words : EntropyVector.Words 1) : (EntropyVector.encode words).size/8=1 := by
  rw [actual_bytes]

theorem actual_code_mass : (SplitMix.seedProgram.law.map scalarCode) (⟨0,by decide⟩ : Code)=
    (4294967296 : ENNReal)⁻¹ := by
  rw [scalar_code_law,uniformLaw_apply]
  norm_num

end GumbelTamperPositive
