-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Source
@[expose] public section

namespace Stochastic.LawApproximation
open scoped ENNReal

theorem atom_abs_le {α : Type*} {actual ideal : PMF α} (slack : ℝ) (hslack : 0 ≤ slack)
    (h : LawApproximation actual ideal 1 (ENNReal.ofReal slack)) (value : α) :
    |(actual value).toReal-(ideal value).toReal| ≤ slack := by
  have hb := h.event_bound {value}
  have hr := h.additive_symm.event_bound {value}
  simp only [one_mul,PMF.toOuterMeasure_apply_singleton] at hb hr
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ideal.apply_ne_top value,ENNReal.ofReal_ne_top⟩) hb
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨actual.apply_ne_top value,ENNReal.ofReal_ne_top⟩) hr
  rw [ENNReal.toReal_add (ideal.apply_ne_top value) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hslack] at h₁
  rw [ENNReal.toReal_add (actual.apply_ne_top value) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hslack] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Stochastic.LawApproximation

namespace Stochastic.Speculative
open scoped BigOperators ENNReal

noncomputable def Plan.acceptanceLaw {M : Nat} (plan : Plan M) : PMF (Option Bool) :=
  (EntropyVector.seedProgram plan.words).law.map (fun words => (plan.runWords words).1.map Outcome.accepted)

/-- The finite words drive the same actual correction status as the exact
maximal-coupling kernel, up to the computed exhaustion defect. -/
theorem Plan.acceptance_error {M : Nat} (plan : Plan M) :
    |(plan.acceptanceLaw (some true)).toReal-((1-plan.pair.totalVariation:ℚ):ℝ)| ≤
      (budgetError M plan.fuel:ℝ) := by
  have h := (plan.pair.bounded_approx plan.fuel).map (fun result => result.map Outcome.accepted)
  rw [budgetDefect_exact,← plan.runWords_value_law,PMF.map_comp] at h
  change LawApproximation plan.acceptanceLaw plan.pair.acceptanceLaw 1 _ at h
  have hb := LawApproximation.atom_abs_le (budgetError M plan.fuel:ℝ)
    (by exact_mod_cast budgetError_nonnegative M plan.fuel) h (some true)
  rw [plan.pair.acceptance_maximal] at hb
  have hn : (0:ℝ) ≤ ((1-plan.pair.totalVariation:ℚ):ℝ) := by
    rw [← plan.pair.acceptance_eq_one_sub_tv]
    exact_mod_cast Finset.sum_nonneg (fun i _ => plan.pair.overlap_nonnegative i)
  rw [ENNReal.toReal_ofReal hn] at hb
  exact hb

end Stochastic.Speculative
