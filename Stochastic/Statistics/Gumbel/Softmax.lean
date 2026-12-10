-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Gumbel.CDF
public import Stochastic.Sampling.Argmax.CDF
@[expose] public section
namespace Stochastic.GumbelIdeal
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem winner_log {n : Nat} (times : Fin (n+1) → ℝ) (positive : ∀ i,0<times i) :
    OrderedArgmax.choose (fun i => -Real.log (times i))=ExponentialRace.winner times := by
  apply (OrderedArgmax.choose_eq_iff _ _).mpr
  have best := OrderedArgmax.choose_wins n (fun i => -times i)
  intro j
  have order : times (ExponentialRace.winner times)≤times j := by
    have h := (best j).1
    change -times j≤-times (ExponentialRace.winner times) at h
    linarith
  refine ⟨neg_le_neg (Real.log_le_log (positive _) order),?_⟩
  intro same
  have equal : times j=times (ExponentialRace.winner times) :=
    (Real.strictMonoOn_log.injOn (positive j) (positive _)) (neg_injective same)
  exact (best j).2 (congrArg Neg.neg equal)

/-- The complete independent ideal Gumbel score vector has exactly the
softmax output law. The deterministic comparison rule has the same tie
policy as the machine kernel; zero ideal tie probability is derived. -/
theorem softmax_mass {n : Nat} (logits : Fin (n+1) → ℝ) (index : Fin (n+1)) :
    ((Measure.pi (fun i => score (logits i))).map OrderedArgmax.choose).real {index}=
      Real.exp (logits index)/(∑ i,Real.exp (logits i)) := by
  let probability : ∀ i,IsProbabilityMeasure (expMeasure (Real.exp (logits i))) := fun i =>
    isProbabilityMeasure_expMeasure (Real.exp_pos _)
  have product : Measure.pi (fun i => score (logits i))=
      (Measure.pi (fun i => expMeasure (Real.exp (logits i)))).map
        (fun times i => -Real.log (times i)) := by
    exact (Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => -Real.log x)).aemeasurable)).symm
  rw [product,Measure.map_map (OrderedArgmax.measurable_choose n) (by fun_prop)]
  have positive : ∀ᵐ times ∂Measure.pi (fun i => expMeasure (Real.exp (logits i))),∀ i,0<times i :=
    Filter.eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually
      (positive_clock (Real.exp (logits i)) (Real.exp_pos _)))
  have same : (fun times => OrderedArgmax.choose (fun i => -Real.log (times i)))=ᵐ[
      Measure.pi (fun i => expMeasure (Real.exp (logits i)))] ExponentialRace.winner :=
    positive.mono (fun times all => winner_log times all)
  change ((Measure.pi (fun i => expMeasure (Real.exp (logits i)))).map
    (fun times => OrderedArgmax.choose (fun i => -Real.log (times i)))).real {index}=_
  rw [Measure.map_congr same]
  exact ExponentialRace.winner_mass _ (fun i => Real.exp_pos (logits i)) index

end Stochastic.GumbelIdeal
