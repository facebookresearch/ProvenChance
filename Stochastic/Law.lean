-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Program
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Kernel.Basic

@[expose] public section

/-!
# Mathematical laws of finite randomized programs

This interpreter uses ideal independent uniform draws. It gives normalized
probability laws, including for dependent continuations.
-/

namespace Stochastic

universe u v

/-- The ideal law of a finite draw, with nonemptiness obtained from its bound. -/
noncomputable def uniformLaw (n : Nat) (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ => (n : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

@[simp] theorem uniformLaw_apply (n : Nat) (hn : 0 < n) (i : Fin n) :
    uniformLaw n hn i = (n : ENNReal)⁻¹ := rfl

@[simp] theorem uniformLaw_support (n : Nat) (hn : 0 < n) :
    (uniformLaw n hn).support = Set.univ := by
  ext i
  simp [PMF.mem_support_iff]

namespace Program

variable {α : Type u} {β : Type v}

/-- Interpret return and sampling as the pure and bind operations of `PMF`. -/
noncomputable def law (p : Program α) : PMF α :=
  match p with
  | .pure a => PMF.pure a
  | .draw n hn next => (uniformLaw n hn).bind (fun i => law (next i))

@[simp] theorem law_pure (a : α) : (Program.pure a).law = PMF.pure a := rfl

@[simp] theorem law_draw (n : Nat) (hn : 0 < n) (next : Fin n → Program α) :
    (Program.draw n hn next).law = (uniformLaw n hn).bind (fun i => (next i).law) := rfl

@[simp] theorem law_uniform (n : Nat) (hn : 0 < n) :
    (uniform n hn).law = uniformLaw n hn := by
  simp only [uniform, law_draw, law_pure, PMF.bind_pure]

/-- The interpreter preserves sequencing, including data-dependent sampling. -/
@[simp] theorem law_bind (p : Program α) (next : α → Program β) :
    (p.bind next).law = p.law.bind (fun a => (next a).law) := by
  induction p with
  | pure a => simp
  | draw n hn children ih =>
      simp only [draw_bind, law_draw, PMF.bind_bind, ih]

@[simp] theorem law_map (p : Program α) (f : α → β) :
    (p.map f).law = p.law.map f := by
  simp only [map, law_bind, law_pure]
  rfl

/-- A finite draw makes each continuation's support reachable. -/
@[simp] theorem support_draw (n : Nat) (hn : 0 < n) (next : Fin n → Program α) :
    (Program.draw n hn next).law.support = ⋃ i, (next i).law.support := by
  simp only [law_draw, PMF.support_bind, uniformLaw_support, Set.mem_univ,
    Set.iUnion_true]

/-- Every terminating finite-sampling program has finite support, even when
its result type (for example `ℝ`) is infinite. -/
theorem finite_support (p : Program α) : p.law.support.Finite := by
  induction p with
  | pure a => simp
  | draw n hn next ih =>
      rw [support_draw]
      exact Set.finite_iUnion ih

open scoped Classical in
private theorem map_pair_apply (p : PMF β) (a x : α) (b : β) :
    (p.map (fun y => (a, y))) (x, b) = if x = a then p b else 0 := by
  classical
  by_cases h : x = a
  · subst x
    simp [PMF.map_apply, Prod.mk.injEq]
  · simp [PMF.map_apply, Prod.mk.injEq, h]

/-- The joint law exposes the conditional law of a dependent continuation. -/
@[simp] theorem law_joint_apply (p : Program α) (next : α → Program β)
    (a : α) (b : β) :
    (p.joint next).law (a, b) = p.law a * (next a).law b := by
  classical
  simp only [joint, law_bind, law_map, PMF.bind_apply, map_pair_apply, mul_ite, mul_zero]
  simp

/-- Separate executions have a product mass function. -/
@[simp] theorem law_pair_apply (p : Program α) (q : Program β) (a : α) (b : β) :
    (p.pair q).law (a, b) = p.law a * q.law b := law_joint_apply p (fun _ => q) a b

/-- Forgetting the continuation's result recovers the first draw's law. -/
@[simp] theorem law_joint_fst (p : Program α) (next : α → Program β) :
    (p.joint next).law.map Prod.fst = p.law := by
  simp only [joint, law_bind, law_map, PMF.map_bind, PMF.map_comp]
  change (p.law.bind (fun a => (next a).law.bind (fun _ => PMF.pure a))) = p.law
  simp only [PMF.bind_const, PMF.bind_pure]

/-- Conditional point mass. The cancellation theorem below requires a
nonzero probability for the conditioning value. -/
noncomputable def conditionalMass (p : Program α) (next : α → Program β)
    (a : α) (b : β) : ENNReal :=
  (p.joint next).law (a, b) / p.law a

/-- On a positive-probability branch, conditioning recovers exactly the
continuation's law. -/
theorem conditionalMass_eq (p : Program α) (next : α → Program β) (a : α)
    (ha : p.law a ≠ 0) (b : β) : conditionalMass p next a b = (next a).law b := by
  rw [conditionalMass, law_joint_apply, mul_comm]
  exact ENNReal.mul_div_cancel_right ha (p.law.apply_ne_top a)

/-- A zero-probability branch has zero conditional mass in this totalized
definition; it is not a conditional probability distribution. -/
theorem conditionalMass_of_zero (p : Program α) (next : α → Program β) (a : α)
    (ha : p.law a = 0) (b : β) : conditionalMass p next a b = 0 := by
  simp [conditionalMass, ha]

open MeasureTheory ProbabilityTheory

/-- Every function is integrable under a finite program's law. The argument
uses finite support, so the result type itself need not be finite. -/
theorem integrable_law [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Type*} [NormedAddCommGroup E] (p : Program α) (f : α → E) :
    Integrable f p.law.toMeasure := by
  have h : IntegrableOn f p.law.support p.law.toMeasure :=
    IntegrableOn.of_finite p.finite_support
  simpa only [IntegrableOn, PMF.restrict_toMeasure_support] using h

/-- A family of programs supplies a Markov kernel on a discrete source.
Measurability is justified by the source space, not postulated. -/
noncomputable def kernel [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] (body : α → Program β) : Kernel α β where
  toFun a := (body a).law.toMeasure
  measurable' := Measurable.of_discrete

@[simp] theorem kernel_apply [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] (body : α → Program β) (a : α) :
    kernel body a = (body a).law.toMeasure := rfl

instance [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] (body : α → Program β) : IsMarkovKernel (kernel body) where
  isProbabilityMeasure a := by
    change IsProbabilityMeasure (body a).law.toMeasure
    infer_instance

end Program

end Stochastic
