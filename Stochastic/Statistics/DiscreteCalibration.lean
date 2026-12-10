-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Law
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Stochastic.DiscreteCalibration

open MeasureTheory

variable {α : Type*} [Fintype α] [LinearOrder α] [MeasurableSpace α]

noncomputable def cumulative (P : Measure α) (x : α) : ℝ := P.real {y | y ≤ x}

/-- The exact lower-tail p-value is conservative for an arbitrary finite
ordered law, including atoms, zero-mass scores and endpoint levels. -/
theorem lower_tail (P : Measure α) [IsFiniteMeasure P] (level : ℝ) (hlevel : 0 ≤ level) :
    P.real {x | cumulative P x ≤ level} ≤ level := by
  classical
  let accepted := Finset.univ.filter (fun x : α => cumulative P x ≤ level)
  by_cases hn : accepted.Nonempty
  · let last := accepted.max' hn
    have hlast : cumulative P last ≤ level :=
      (Finset.mem_filter.mp (accepted.max'_mem hn)).2
    have hsub : {x | cumulative P x ≤ level} ⊆ {y | y ≤ last} := by
      intro x hx
      apply accepted.le_max' x
      simp only [accepted, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
    exact (measureReal_mono hsub).trans hlast
  · have he : {x | cumulative P x ≤ level} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hn
      exact ⟨x, by simp only [accepted, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx⟩
    rw [he, measureReal_empty]
    exact hlevel

end Stochastic.DiscreteCalibration
