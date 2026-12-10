-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Law
public import PolyFun.Control.Monad.Measure.Expectation
public import PolyFun.Control.Monad.Algebra.WP

@[expose] public section

/-!
# Expectation reasoning through Lean's standard weakest-precondition interface

The executable finite program has a lawful measure semantics. PolyFun supplies
the expectation algebra and its exact `Std.WP` interpretation; this module does
not introduce another program logic. Expectations include all probability mass.
For `Option` outputs a postcondition must explicitly charge failures when a
failure-inclusive guarantee is intended.
-/

namespace Stochastic.Program

open MeasureTheory
open scoped ENNReal
open Std.WP

private theorem pmf_toMeasure_sum {α : Type*} [MeasurableSpace α] (p : PMF α) :
    p.toMeasure = Measure.sum (fun a => p a • Measure.dirac a) := by
  classical
  ext s hs
  simp only [PMF.toMeasure_apply _ hs, Measure.sum_apply _ hs, smul_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul, Set.indicator_apply, Pi.one_apply,
    mul_ite, mul_one, mul_zero]

/-- PMF sequencing agrees with measurable Giry bind even when the source space
is not discrete. Measurability of the continuation remains an explicit premise. -/
theorem pmf_toMeasure_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : PMF α) (f : α → PMF β) (hf : Measurable fun a => (f a).toMeasure) :
    (p.bind f).toMeasure = p.toMeasure.bind (fun a => (f a).toMeasure) := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.bind_apply hs hf.aemeasurable,
    pmf_toMeasure_sum, lintegral_sum_measure]
  congr 1
  funext a
  have hvalue : Measurable (fun x => (f x).toMeasure s) := (Measure.measurable_coe hs).comp hf
  rw [lintegral_smul_measure, lintegral_dirac' a hvalue]
  rfl

noncomputable instance : EvalDistSemantics Program where
  denote p := p.law.toMeasure
  apply_univ_le_one p := by simp

noncomputable instance : LawfulEvalDistSemantics Program where
  denote_pure x := PMF.toMeasure_pure x
  denote_bind p f hf := by
    change (p.bind f).law.toMeasure = p.law.toMeasure.bind (fun a => (f a).law.toMeasure)
    rw [law_bind]
    exact pmf_toMeasure_bind p.law (fun a => (f a).law) hf

/-- The upstream nonnegative expectation algebra of finite executable programs. -/
@[instance_reducible] noncomputable def expectationAlgebra : MAlgOrdered Program ℝ≥0∞ :=
  ExpectationWP.algebra Program

/-- Install locally to use `Std.WP`, its transformer instances, and `vcgen`. -/
@[instance_reducible] noncomputable def expectationWP : WPMonad Program ℝ≥0∞ EStack⟨⟩ := by
  letI := expectationAlgebra
  exact MAlgOrdered.toWPMonad

/-- The standard weakest precondition is the integral of the postcondition
under the same program law used by the statistical analysis. -/
theorem expectationWP_eq {α : Type} [MeasurableSpace α] (p : Program α)
    (post : α → ℝ≥0∞) (hpost : Measurable post) :
    (expectationWP.toWP α).wp p post estack⟨⟩ = ∫⁻ a, post a ∂p.law.toMeasure := by
  change (ExpectationWP.algebra Program).μ (p >>= fun a => pure (post a)) = _
  exact ExpectationWP.algebra_μ_bind_pure p hpost

theorem lintegral_law {α : Type} [MeasurableSpace α] (p : Program α)
    (post : α → ℝ≥0∞) (hpost : Measurable post) :
    (∫⁻ a, post a ∂p.law.toMeasure) = ∑' a, p.law a * post a := by
  rw [pmf_toMeasure_sum, lintegral_sum_measure]
  congr 1
  funext a
  rw [lintegral_smul_measure, lintegral_dirac' a hpost, smul_eq_mul]

namespace Expectation

noncomputable scoped instance : MAlgOrdered Program ℝ≥0∞ := expectationAlgebra

noncomputable scoped instance : WPMonad Program ℝ≥0∞ EStack⟨⟩ := by
  letI := expectationAlgebra
  exact MAlgOrdered.toWPMonad

end Expectation

open scoped Expectation

theorem wp_uniform (n : Nat) (hn : 0 < n) (post : Fin n → ℝ≥0∞) (epost : EStack⟨⟩) :
    wp (Program.uniform n hn) post epost =
      ∫⁻ i, post i ∂(uniformLaw n hn).toMeasure := by
  cases epost
  simpa only [law_uniform] using
    expectationWP_eq (Program.uniform n hn) post Measurable.of_discrete

/-- `vcgen`'s operation rule for a finite draw. The rule computes an
expectation under the exact draw law; it does not demand a pointwise bound. -/
@[spec] theorem spec_uniform (n : Nat) (hn : 0 < n) (post : Fin n → ℝ≥0∞) :
    ⦃ ∫⁻ i, post i ∂(uniformLaw n hn).toMeasure ⦄ Program.uniform n hn ⦃ post ⦄ := by
  rw [WP.triple_iff, wp_uniform]

theorem lintegral_uniform_two (post : Fin 2 → ℝ≥0∞) :
    (∫⁻ i, post i ∂(uniformLaw 2 (by decide)).toMeasure) =
      (2 : ℝ≥0∞)⁻¹ * post 0 + (2 : ℝ≥0∞)⁻¹ * post 1 := by
  have h := lintegral_law (Program.uniform 2 (by decide)) post Measurable.of_discrete
  simpa [law_uniform, tsum_fintype, uniformLaw_apply, Fin.sum_univ_two] using h

end Stochastic.Program
