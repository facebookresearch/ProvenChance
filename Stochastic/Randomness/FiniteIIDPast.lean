-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Probability.Independence.Integration
@[expose] public section
namespace Stochastic.FiniteIIDPast
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (draws : Nat → Ω → β)

def past (n : Nat) (ω : Ω) (i : Fin n) : β := draws i.val ω

theorem measurable_past (measurable : ∀ n, Measurable (draws n)) (n : Nat) :
    Measurable (past draws n) := Measurable.of_eval (fun i => measurable i.val)

/-- The next innovation is independent of the entire earlier finite history,
so an adaptive continuation event can depend on every preceding output. -/
theorem past_independent_current (measurable : ∀ n, Measurable (draws n))
    (independent : iIndepFun draws μ) (n : Nat) : IndepFun (past draws n) (draws n) μ := by
  have disjoint : Disjoint (Finset.range n) ({n} : Finset Nat) := by
    apply Finset.disjoint_left.mpr
    intro i before current
    have hi := Finset.mem_range.mp before
    have he := Finset.mem_singleton.mp current
    omega
  let left : ((Finset.range n) → β) → (Fin n → β) :=
    fun values i => values ⟨i.val,Finset.mem_range.mpr i.isLt⟩
  let right : (({n} : Finset Nat) → β) → β := fun values => values ⟨n,Finset.mem_singleton.mpr rfl⟩
  have leftMeasurable : Measurable left := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply _
  have rightMeasurable : Measurable right := measurable_pi_apply _
  have h := independent.indepFun_finset (Finset.range n) {n} disjoint measurable
  exact h.comp leftMeasurable rightMeasurable

/-- A history-dependent weight and the next draw's cost factor without
assuming that the stopping time is independent of the draws. -/
theorem weighted_cost (measurable : ∀ n, Measurable (draws n)) (independent : iIndepFun draws μ)
    (n : Nat) (weight : (Fin n → β) → ENNReal) (cost : β → ENNReal)
    (weightMeasurable : Measurable weight) (costMeasurable : Measurable cost) :
    (∫⁻ ω, weight (past draws n ω)*cost (draws n ω) ∂μ)=
      (∫⁻ ω, weight (past draws n ω) ∂μ)*(∫⁻ ω, cost (draws n ω) ∂μ) := by
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (weightMeasurable.comp (measurable_past draws measurable n)) (costMeasurable.comp (measurable n))
    ((past_independent_current μ draws measurable independent n).comp weightMeasurable costMeasurable)

end Stochastic.FiniteIIDPast
