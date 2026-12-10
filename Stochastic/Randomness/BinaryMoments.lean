-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.FiniteIIDMoments

@[expose] public section

/-! Arbitrary bounded observables of the executed GF(2^32) polynomial
counter. W complete UInt64 source words give 2W-wise word laws. Moment
transfer applies to different deterministic observables at different sites,
including fixed-input quantizers; no independence of their full vectors is
asserted when the vector is longer than the independence budget. -/

namespace Stochastic.BinaryMoments

open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def wordProgram : Program (Fin BinaryGenerator.cardinal) :=
  Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive

noncomputable def observable {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (i : Fin N)
    (source : EntropyVector.Words W) : ℝ :=
  data i (BinaryGenerator.seededIndex source (points i))-wordProgram.expect (data i)

theorem word_law {W : Nat} (hW : 0 < W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (point : Fin BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).law.map
      (fun source : EntropyVector.Words W => BinaryGenerator.seededIndex source point) = wordProgram.law := by
  have h := congrArg (fun law : PMF (Fin 1 → Fin BinaryGenerator.cardinal) =>
    law.map (fun values => values 0)) (BinaryGenerator.tuple_law (n := W)
      (fun _ : Fin 1 => point) (fun _ _ _ => Subsingleton.elim _ _) (by omega) hbudget)
  have hp : (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive 1).law.map
      (fun values => values 0) = wordProgram.law := RademacherFamily.iid_coordinate_law wordProgram 0
  simpa only [PMF.map_comp,Function.comp_def] using h.trans hp

theorem observable_measurable {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (i : Fin N) :
    Measurable (observable (W := W) points data i) :=
  ((Measurable.of_discrete (f := data i)).comp (BinaryGenerator.measurable_seededIndex (points i))).sub_const _

theorem mean_abs_le (data : Fin BinaryGenerator.cardinal → ℝ) (R : ℝ)
    (hdata : ∀ value, |data value| ≤ R) : |wordProgram.expect data| ≤ R := by
  apply abs_le.mpr
  constructor
  · simpa only [Program.expect_const] using wordProgram.expect_mono (fun value => (abs_le.mp (hdata value)).1)
  · simpa only [Program.expect_const] using wordProgram.expect_mono (fun value => (abs_le.mp (hdata value)).2)

theorem observable_memLp {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (R : Fin N → ℝ)
    (hdata : ∀ i value, |data i value| ≤ R i) (i : Fin N) (j : Nat) :
    MemLp (observable (W := W) points data i) j (EntropyVector.seedProgram W).law.toMeasure := by
  apply MemLp.of_bound (observable_measurable points data i).aestronglyMeasurable (2*R i)
  exact Filter.Eventually.of_forall (fun source => by
    simp only [observable,Real.norm_eq_abs]
    have h := abs_sub_le (data i (BinaryGenerator.seededIndex source (points i))) 0 (wordProgram.expect (data i))
    simp only [sub_zero,zero_sub,abs_neg] at h
    have hx := hdata i (BinaryGenerator.seededIndex source (points i))
    have hmean := mean_abs_le (data i) (R i) (hdata i)
    linarith)

theorem limited_independent {W N : Nat} (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) :
    LimitedIndependent (W*2) (observable (W := W) points data) (EntropyVector.seedProgram W).law.toMeasure := by
  intro t sites hinj ht
  have h := BinaryGenerator.independent_tuple (n := W) (fun j => points (sites j)) (distinct.comp hinj) ht hbudget
  exact h.comp (fun j value => data (sites j) value-wordProgram.expect (data (sites j)))
    (fun _ => Measurable.of_discrete)

theorem integral_from_word_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (word : Ω → Fin BinaryGenerator.cardinal) (hmeasurable : Measurable word)
    (hlaw : P.map word = wordProgram.law.toMeasure) (f : Fin BinaryGenerator.cardinal → ℝ) :
    (∫ value, f (word value) ∂P) = wordProgram.expect f := by
  rw [Program.expect_eq_integral,← hlaw]
  exact (integral_map hmeasurable.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable).symm

theorem marginal_moments {W N : Nat} (hW : 0 < W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (i : Fin N) (j : Nat) :
    (∫ source, observable (W := W) points data i source^j ∂(EntropyVector.seedProgram W).law.toMeasure) =
      ∫ values, FiniteIIDMoments.reference wordProgram data i values^j ∂(Program.iid N wordProgram).law.toMeasure := by
  have hsource : (EntropyVector.seedProgram W).law.toMeasure.map
      (fun source => BinaryGenerator.seededIndex source (points i)) = wordProgram.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (BinaryGenerator.measurable_seededIndex (points i))]
    exact congrArg PMF.toMeasure (word_law hW hbudget (points i))
  have href : (Program.iid N wordProgram).law.toMeasure.map (fun values => values i) = wordProgram.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_pi_apply i),RademacherFamily.iid_coordinate_law]
  have hs := integral_from_word_law _ _ (BinaryGenerator.measurable_seededIndex (points i)) hsource
    (fun value => (data i value-wordProgram.expect (data i))^j)
  have hr := integral_from_word_law _ _ (measurable_pi_apply i) href
    (fun value => (data i value-wordProgram.expect (data i))^j)
  exact hs.trans hr.symm

theorem reference_memLp {N : Nat} (data : Fin N → Fin BinaryGenerator.cardinal → ℝ)
    (R : Fin N → ℝ) (hdata : ∀ i value, |data i value| ≤ R i) (i : Fin N) (j : Nat) :
    MemLp (FiniteIIDMoments.reference wordProgram data i) j (Program.iid N wordProgram).law.toMeasure := by
  apply MemLp.of_bound (FiniteIIDMoments.reference_measurable wordProgram data i).aestronglyMeasurable (2*R i)
  exact Filter.Eventually.of_forall (fun values => by
    simp only [FiniteIIDMoments.reference,Real.norm_eq_abs]
    have h := abs_sub_le (data i (values i)) 0 (wordProgram.expect (data i))
    simp only [sub_zero,zero_sub,abs_neg] at h
    have hx := hdata i (values i)
    have hmean := mean_abs_le (data i) (R i) (hdata i)
    linarith)

theorem weighted_moment {W N j : Nat} (hW : 0 < W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (R : Fin N → ℝ)
    (hdata : ∀ i value, |data i value| ≤ R i) (weights : Fin N → ℝ) (hj : j ≤ W*2) :
    (∫ source, (∑ i : Fin N, weights i*observable (W := W) points data i source)^j
      ∂(EntropyVector.seedProgram W).law.toMeasure) =
        (Program.iid N wordProgram).expect (fun values =>
          (∑ i : Fin N, weights i*FiniteIIDMoments.reference wordProgram data i values)^j) := by
  rw [Program.expect_eq_integral]
  have href : LimitedIndependent (W*2) (FiniteIIDMoments.reference wordProgram data)
      (Program.iid N wordProgram).law.toMeasure := by
    intro t sites hinj _
    exact (FiniteIIDMoments.reference_independent wordProgram data).precomp hinj
  exact MomentPolynomial.weighted_sum_power_transfer weights (limited_independent hbudget points distinct data)
    href hj (fun i => observable_memLp points data R hdata i (W*2))
    (fun i => reference_memLp data R hdata i (W*2))
    (fun i j _ => marginal_moments hW hbudget points data i j)

theorem weighted_even_moment {W N m : Nat} (hm : 0 < m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hdata : ∀ i value, |data i value| ≤ R i) (weights : Fin N → ℝ) :
    (EntropyVector.seedProgram W).expect
      (fun source => (∑ i : Fin N, weights i*observable (W := W) points data i source)^(2*m)) ≤
        2*(6*(m : ℝ))^m*(∑ i : Fin N, weights i^2*(R i)^2)^m := by
  rw [Program.expect_eq_integral,weighted_moment (by omega : 0 < W) hbudget points distinct data R hdata weights (by omega)]
  exact FiniteIIDMoments.weighted_even_moment wordProgram data R hR hdata weights m hm

end Stochastic.BinaryMoments
