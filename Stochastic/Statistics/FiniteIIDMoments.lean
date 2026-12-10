-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.FiniteSubGaussian
public import Stochastic.Randomness.RademacherFamily

@[expose] public section

/-! Independent reference moments for bounded, possibly different finite
marginals. The bounds are later transferred to the actual polynomial words;
independence is used only for this reference calculation. -/

namespace Stochastic.FiniteIIDMoments

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]

theorem coordinate_expect {N : Nat} (p : Program α) (i : Fin N) (f : α → ℝ) :
    (Program.iid N p).expect (fun values => f (values i)) = p.expect f := by
  calc
    _ = ((Program.iid N p).map (fun values => values i)).expect f := (Program.expect_map _ _ _).symm
    _ = _ := by
      rw [Program.expect_eq_integral,Program.law_map,RademacherFamily.iid_coordinate_law,
        ← Program.expect_eq_integral]

noncomputable def reference {N : Nat} (p : Program α) (data : Fin N → α → ℝ)
    (i : Fin N) (values : Fin N → α) : ℝ := data i (values i)-p.expect (data i)

theorem reference_measurable {N : Nat} (p : Program α) (data : Fin N → α → ℝ) (i : Fin N) :
    Measurable (reference p data i) :=
  ((Measurable.of_discrete (f := data i)).comp (measurable_pi_apply i)).sub_const _

theorem radius_parameter (R : ℝ) (hR : 0 ≤ R) :
    ((‖R-(-R)‖₊/2)^2 : ℝ≥0) = NNReal.mk (R^2) (sq_nonneg R) := by
  apply NNReal.coe_injective
  simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_mk,coe_nnNorm]
  norm_num only [NNReal.coe_ofNat]
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ R-(-R))]
  ring

theorem reference_subGaussian {N : Nat} (p : Program α) (data : Fin N → α → ℝ)
    (R : Fin N → ℝ) (hR : ∀ i, 0 ≤ R i) (hdata : ∀ i a, |data i a| ≤ R i) (i : Fin N) :
    HasSubgaussianMGF (reference p data i) (NNReal.mk ((R i)^2) (sq_nonneg _)) (Program.iid N p).law.toMeasure := by
  have hmean : (∫ values, data i (values i) ∂(Program.iid N p).law.toMeasure) = p.expect (data i) :=
    (Program.expect_eq_integral _ _).symm.trans (coordinate_expect p i (data i))
  have hb : ∀ᵐ values ∂(Program.iid N p).law.toMeasure,
      data i (values i) ∈ Set.Icc (-(R i)) (R i) :=
    Filter.Eventually.of_forall (fun values => abs_le.mp (hdata i (values i)))
  have h := hasSubgaussianMGF_of_mem_Icc
    (((Measurable.of_discrete (f := data i)).comp (measurable_pi_apply i)).aemeasurable) hb
  simp only [Function.comp_def] at h
  rw [hmean,radius_parameter (R i) (hR i)] at h
  exact h

theorem reference_independent {N : Nat} (p : Program α) (data : Fin N → α → ℝ) :
    iIndepFun (reference p data) (Program.iid N p).law.toMeasure := by
  exact (Program.independent_iid N p).comp
    (fun i a => data i a-p.expect (data i)) (fun _ => Measurable.of_discrete)

theorem weighted_even_moment {N : Nat} (p : Program α) (data : Fin N → α → ℝ)
    (R : Fin N → ℝ) (hR : ∀ i, 0 ≤ R i) (hdata : ∀ i a, |data i a| ≤ R i)
    (weights : Fin N → ℝ) (m : Nat) (hm : 0 < m) :
    (Program.iid N p).expect (fun values => (∑ i : Fin N, weights i*reference p data i values)^(2*m)) ≤
      2*(6*(m : ℝ))^m*(∑ i : Fin N, weights i^2*(R i)^2)^m := by
  let c (i : Fin N) : ℝ≥0 := NNReal.mk (weights i^2) (sq_nonneg _)*NNReal.mk ((R i)^2) (sq_nonneg _)
  have hi : iIndepFun (fun i values => weights i*reference p data i values) (Program.iid N p).law.toMeasure :=
    (reference_independent p data).comp (fun i x => weights i*x) (fun _ => measurable_const.mul measurable_id)
  have hs : HasSubgaussianMGF (fun values => ∑ i : Fin N, weights i*reference p data i values)
      (∑ i : Fin N, c i) (Program.iid N p).law.toMeasure :=
    HasSubgaussianMGF.sum_of_iIndepFun hi
      (fun i _ => (reference_subGaussian p data R hR hdata i).const_mul (weights i))
  have h := FiniteSubGaussian.even_moment (Program.iid N p) _ _ hs m hm
  simpa only [NNReal.coe_sum,c,NNReal.coe_mul,NNReal.coe_mk] using h

end Stochastic.FiniteIIDMoments
