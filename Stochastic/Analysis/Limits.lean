-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness

@[expose] public section

namespace Stochastic.RandomnessLimits

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Finite numerical output cannot have a non-atomic Gaussian law or a
nontrivial all-event envelope to that law. Observable couplings are necessary. -/
theorem finite_program_gaussian (p : Program ℝ) (mean : ℝ) (variance : ℝ≥0)
    (hv : variance ≠ 0) (δ : ENNReal)
    (h : LawEnvelope (Probability.ofProgram p) (Probability.normal mean variance) δ) :
    1 ≤ δ := by
  let _ : NullSingletonClass (gaussianReal mean variance) := nullSingletonClass_gaussianReal hv
  have hs : MeasurableSet p.law.support := p.finite_support.measurableSet
  have hp : p.law.toMeasure p.law.support = 1 :=
    (p.law.toMeasure_apply_eq_one_iff hs).mpr (Set.Subset.refl _)
  have hg : gaussianReal mean variance p.law.support = 0 :=
    p.finite_support.measure_zero _
  have hb := h.event_bound p.law.support hs
  change p.law.toMeasure p.law.support ≤ gaussianReal mean variance p.law.support+δ at hb
  simpa only [hp, hg, zero_add] using hb

/-- A deterministic map of `S` uniformly distributed seeds occupies at most
`S` of the `W^n` ideal equally likely word prefixes. This is a lower bound,
not a purported pseudorandomness certificate. -/
theorem finite_seed_prefix (S W n : Nat) (hS : 0 < S) (hW : 0 < W)
    (output : Fin S → (Fin n → Fin W)) (δ : ENNReal)
    (h : LawEnvelope
      ((Probability.ofProgram (Program.uniform S hS)).map output Measurable.of_discrete)
      (Probability.ofProgram (Program.iid n (Program.uniform W hW))) δ) :
    1-(S : ENNReal)*((W : ENNReal)⁻¹)^n ≤ δ := by
  classical
  let support : Finset (Fin n → Fin W) := Finset.univ.image output
  have hs : MeasurableSet (support : Set (Fin n → Fin W)) := support.finite_toSet.measurableSet
  have hpre : output ⁻¹' (support : Set (Fin n → Fin W)) = Set.univ := by
    ext seed
    simp [support]
  have ha : ((Probability.ofProgram (Program.uniform S hS)).map output Measurable.of_discrete).measure
      support = 1 := by
    rw [Probability.map_measure, Measure.map_apply Measurable.of_discrete hs, hpre, measure_univ]
  have hi : (Program.iid n (Program.uniform W hW)).law.toMeasure support =
      (support.card : ENNReal)*((W : ENNReal)⁻¹)^n := by
    rw [PMF.toMeasure_apply_finset]
    simp only [Program.law_iid_apply, Program.law_uniform, uniformLaw_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  have hc : support.card ≤ S := by
    exact (Finset.card_image_le).trans_eq (by simp)
  have hb := h.event_bound (support : Set (Fin n → Fin W)) hs
  rw [ha] at hb
  change 1 ≤ (Program.iid n (Program.uniform W hW)).law.toMeasure support+δ at hb
  rw [hi] at hb
  have hh : 1 ≤ (S : ENNReal)*((W : ENNReal)⁻¹)^n+δ :=
    hb.trans (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) le_rfl)
  exact (tsub_le_iff_right).mpr (by simpa only [add_comm] using hh)

end Stochastic.RandomnessLimits
