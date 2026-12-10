-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitEntropy

@[expose] public section

namespace Stochastic.BitProgram

open MeasureTheory
open scoped ENNReal

variable {α : Type*} {n w : Nat}

theorem dyadic_information (law : PMF α) (value : α) (queries : Nat)
    (hmass : law value = (2⁻¹ : ENNReal)^queries) :
    information law value = (queries : ℝ) := by
  unfold information
  rw [hmass,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    Real.log_pow,Real.log_inv]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  field_simp

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem entropy_eq_word_queries (p : BitProgram α n) (hn : n ≤ w*64)
    (hmass : ∀ source : EntropyVector.Words w,
      (program p).law (fromWords p hn source).1 =
        (2⁻¹ : ENNReal)^(fromWords p hn source).2) :
    entropy (program p).law = (evaluation p).expect (fun result => (result.2 : ℝ)) := by
  have hv := congrArg (fun law : PMF (α × Nat) => law.map Prod.fst) (word_law p hn)
  simp only [PMF.map_comp,Function.comp_def] at hv
  have hv' : (EntropyVector.seedProgram w).law.map (fun source => (fromWords p hn source).1) =
      (program p).law := by
    simpa only [program,Program.law_map] using hv
  rw [entropy_program,
    expect_of_map_law (EntropyVector.seedProgram w)
      (fun source => (fromWords p hn source).1) (program p) hv' (information (program p).law),
    expect_of_map_law (EntropyVector.seedProgram w) (fromWords p hn)
      (evaluation p) (word_law p hn) (fun result => (result.2 : ℝ))]
  congr 1
  funext source
  exact dyadic_information _ _ _ (hmass source)

end Stochastic.BitProgram
