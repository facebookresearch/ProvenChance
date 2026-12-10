-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.BinaryMoments
public import Stochastic.Statistics.LinearMoments
public import Stochastic.Statistics.MedianBound
@[expose] public section
namespace Stochastic.LimitedMedian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [DiscreteMeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
theorem mean_abs_le (p : Program α) (data : α → ℝ) (R : ℝ)
    (hdata : ∀ value, |data value| ≤ R) : |p.expect data| ≤ R := by
  apply abs_le.mpr
  constructor
  · simpa only [Program.expect_const] using
      p.expect_mono (fun value => (abs_le.mp (hdata value)).1)
  · simpa only [Program.expect_const] using
      p.expect_mono (fun value => (abs_le.mp (hdata value)).2)

noncomputable def centered {N : Nat} (p : Program α) (X : Fin N → Ω → α)
    (data : Fin N → α → ℝ) (i : Fin N) (omega : Ω) : ℝ :=
  data i (X i omega)-p.expect (data i)

theorem centered_measurable {N : Nat} (p : Program α) (X : Fin N → Ω → α)
    (hX : ∀ i, Measurable (X i)) (data : Fin N → α → ℝ) (i : Fin N) :
    Measurable (centered p X data i) :=
  (Measurable.of_discrete.comp (hX i)).sub_const _

theorem centered_memLp {N : Nat} (p : Program α) (X : Fin N → Ω → α)
    (hX : ∀ i, Measurable (X i)) (data : Fin N → α → ℝ) (R : Fin N → ℝ)
    (hdata : ∀ i value, |data i value| ≤ R i) (i : Fin N) (j : Nat) :
    MemLp (centered p X data i) j μ := by
  apply MemLp.of_bound (centered_measurable p X hX data i).aestronglyMeasurable (2*R i)
  exact Filter.Eventually.of_forall fun omega => by
    simp only [centered,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by
      have ha := hdata i (X i omega)
      have hb := mean_abs_le p (data i) (R i) (hdata i)
      linarith)

omit [IsProbabilityMeasure μ] in
theorem mapped_integral (p : Program α) (X : Ω → α) (hX : Measurable X)
    (hlaw : μ.map X=p.law.toMeasure) (g : α → ℝ) :
    (∫ omega, g (X omega) ∂μ)=p.expect g := by
  rw [Program.expect_eq_integral,← hlaw]
  exact (integral_map hX.aemeasurable (Measurable.of_discrete (f := g)).aestronglyMeasurable).symm

omit [IsProbabilityMeasure μ] in
theorem marginal_power {N : Nat} (p : Program α) (X : Fin N → Ω → α)
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, μ.map (X i)=p.law.toMeasure)
    (data : Fin N → α → ℝ) (i : Fin N) (j : Nat) :
    (∫ omega, centered p X data i omega^j ∂μ)=
      ∫ values, FiniteIIDMoments.reference p data i values^j ∂(Program.iid N p).law.toMeasure := by
  have hcoord : (Program.iid N p).law.toMeasure.map (fun values => values i)=p.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_pi_apply i),RademacherFamily.iid_coordinate_law]
  exact (mapped_integral p (X i) (hX i) (hlaw i)
    (fun value => (data i value-p.expect (data i))^j)).trans
      (mapped_integral (μ := (Program.iid N p).law.toMeasure) p (fun values : Fin N → α => values i) (measurable_pi_apply i) hcoord
        (fun value => (data i value-p.expect (data i))^j)).symm

theorem centered_even_moment {N m : Nat} (p : Program α) (X : Fin N → Ω → α)
    (hm : 0 < m) (hX : ∀ i, Measurable (X i))
    (hindependent : LimitedIndependent (2*m) X μ)
    (hlaw : ∀ i, μ.map (X i)=p.law.toMeasure)
    (data : Fin N → α → ℝ) (R : Fin N → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hdata : ∀ i value, |data i value| ≤ R i) (weights : Fin N → ℝ) :
    (∫ omega, (∑ i : Fin N, weights i*centered p X data i omega)^(2*m) ∂μ) ≤
      2*(6*(m : ℝ))^m*(∑ i : Fin N, weights i^2*(R i)^2)^m := by
  have hc : LimitedIndependent (2*m) (centered p X data) μ :=
    hindependent.comp (fun i value => data i value-p.expect (data i))
      (fun _ => Measurable.of_discrete)
  have hr : LimitedIndependent (2*m) (FiniteIIDMoments.reference p data)
      (Program.iid N p).law.toMeasure := by
    intro t sites distinct _
    exact (FiniteIIDMoments.reference_independent p data).precomp distinct
  rw [MomentPolynomial.weighted_sum_power_transfer weights hc hr le_rfl
    (fun i => centered_memLp p X hX data R hdata i (2*m))
    (fun i => by
      apply MemLp.of_bound (FiniteIIDMoments.reference_measurable p data i).aestronglyMeasurable (2*R i)
      exact Filter.Eventually.of_forall fun values => by
        simp only [FiniteIIDMoments.reference,Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by
          have ha := hdata i (values i)
          have hb := mean_abs_le p (data i) (R i) (hdata i)
          linarith))
    (fun i j _ => marginal_power p X hX hlaw data i j)]
  rw [← Program.expect_eq_integral]
  exact FiniteIIDMoments.weighted_even_moment p data R hR hdata weights m hm

end Stochastic.LimitedMedian
