-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Dependency
public import Stochastic.IID
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section

namespace Stochastic

open MeasureTheory ProbabilityTheory

universe u

namespace Tape

variable {α : Type u} [MeasurableSpace α]

noncomputable def law (p : Probability α) : Measure (Nat → α) :=
  Measure.infinitePi (fun _ => p.measure)

instance (p : Probability α) : IsProbabilityMeasure (law p) := by
  unfold law
  infer_instance

def take (n : Nat) (tape : Nat → α) : Fin n → α := fun i => tape i

@[fun_prop] theorem measurable_prefix (n : Nat) : Measurable (take (α := α) n) := by
  exact Measurable.of_eval (fun i : Fin n => measurable_pi_apply (i : Nat))

theorem coordinate_law (p : Probability α) (i : Nat) :
    (law p).map (fun tape => tape i) = p.measure := Measure.infinitePi_map_eval _ i

theorem independent (p : Probability α) : iIndepFun (fun i (tape : Nat → α) => tape i) (law p) :=
  iIndepFun_infinitePi (fun _ => measurable_id)

/-- Every finite prefix has exactly the finite IID program law. -/
theorem prefix_law (p : Probability α) (n : Nat) :
    (law p).map (take n) = Measure.pi (fun _ : Fin n => p.measure) := by
  unfold law take
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

theorem program_prefix_law [MeasurableSingletonClass α] (p : Program α) (n : Nat) :
    (law (Probability.ofProgram p)).map (take n) = (Program.iid n p).law.toMeasure := by
  rw [prefix_law, Program.law_iid_toMeasure]
  rfl

/-- History at time `n` contains exactly the sites strictly before `n`. -/
def history : Filtration Nat (inferInstance : MeasurableSpace (Nat → α)) where
  seq n := Filtration.piFinset (X := fun _ : Nat => α) (Finset.range n)
  mono' _ _ h := Filtration.piFinset.mono (Finset.range_mono h)
  le' n := Filtration.piFinset.le (Finset.range n)

theorem measurable_of_sites (v : DependentValue α ℝ) (n : Nat)
    (h : v.sites ⊆ Finset.range n) : Measurable[history n] v.realize := by
  have hr : Measurable[history n] ((Finset.range n).restrict : (Nat → α) → _) :=
    comap_measurable _
  have hm : Measurable (fun x : (Finset.range n) → α =>
      fun i : v.sites => x ⟨i, h i.property⟩) :=
    Measurable.of_eval (fun i : v.sites =>
      measurable_pi_apply (⟨i, h i.property⟩ : Finset.range n))
  exact v.measurable_evaluate.comp (hm.comp hr)

/-- The prefix constructor supplies its own history footprint. Callers do not
have to re-create the filtration or prove a site inclusion for each algorithm. -/
theorem measurable_prefixValue (n : Nat) (f : (Fin n → α) → ℝ) (hf : Measurable f) :
    Measurable[history n] (DependentValue.prefixValue n f hf).realize :=
  measurable_of_sites _ n (by simp)

theorem fresh_independent_history (p : Probability α) (n : Nat) :
    IndepFun (fun tape : Nat → α => tape n) ((Finset.range n).restrict) (law p) := by
  let past : DependentValue α ((Finset.range n) → α) :=
    ⟨Finset.range n, id, measurable_id⟩
  have hi : IndepFun past.realize (DependentValue.sample n).realize (law p) := by
    change IndepFun past.realize (DependentValue.sample n).realize
      (Measure.infinitePi (fun _ => p.measure))
    have hs : past.sites = Finset.range n := rfl
    stoch_independence
  exact hi.symm

/-- Conditional expectation of a fresh measurable observation is its ordinary
expectation. The conditioning algebra is extracted from the sampling sites. -/
theorem fresh_condExp (p : Probability α) (n : Nat) (f : α → ℝ) (hf : Measurable f) :
    (law p)[fun tape => f (tape n) | history n] =ᵐ[law p]
      fun _ => ∫ x, f x ∂p.measure := by
  have hi := fresh_independent_history p n
  have he : Measurable (fun tape : Nat → α => tape n) := measurable_pi_apply n
  have hm : StronglyMeasurable[MeasurableSpace.comap (fun tape : Nat → α => tape n)
      (inferInstance : MeasurableSpace α)] (fun tape => f (tape n)) :=
    (hf.comp (comap_measurable _)).stronglyMeasurable
  have hc := condExp_indep_eq he.comap_le (history.le n) hm hi
  have hInt : (∫ tape, f (tape n) ∂law p) = ∫ x, f x ∂p.measure := by
    rw [← coordinate_law p n, integral_map he.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
  simpa only [hInt] using hc

end Tape
end Stochastic
