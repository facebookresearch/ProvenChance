-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Probability
public import Mathlib.Probability.Kernel.Composition.CompMap

@[expose] public section

namespace Stochastic

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u v w z

/-- A normalized, measurable transition between possibly continuous states. -/
structure Transition (α : Type u) (β : Type v) [MeasurableSpace α] [MeasurableSpace β] where
  kernel : Kernel α β
  normalized : IsMarkovKernel kernel

namespace Transition

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

instance (p : Transition α β) : IsMarkovKernel p.kernel := p.normalized

@[ext] theorem ext {p q : Transition α β} (h : p.kernel = q.kernel) : p = q := by
  cases p
  cases q
  cases h
  rfl

noncomputable def pure (f : α → β) (hf : Measurable f) : Transition α β :=
  ⟨Kernel.deterministic f hf, inferInstance⟩

noncomputable def identity : Transition α α := ⟨Kernel.id, inferInstance⟩

noncomputable def compose (p : Transition α β) (q : Transition β γ) : Transition α γ :=
  ⟨q.kernel ∘ₖ p.kernel, inferInstance⟩

noncomputable def map (p : Transition α β) (f : β → γ) (hf : Measurable f) : Transition α γ :=
  p.compose (pure f hf)

noncomputable def carry (p : Transition α β) : Transition α (α × β) :=
  ⟨Kernel.id ×ₖ p.kernel, inferInstance⟩

/-- Bind retains the input state, allowing the continuation to use both its
input and the newly sampled result. -/
noncomputable def bind (p : Transition α β) (q : Transition (α × β) γ) : Transition α γ :=
  p.carry.compose q

noncomputable def ofFamily (p : α → Probability β)
    (hp : Measurable (fun a => (p a).measure)) : Transition α β :=
  ⟨⟨fun a => (p a).measure, hp⟩, ⟨fun a => (p a).normalized⟩⟩

noncomputable def ofProgram [DiscreteMeasurableSpace α] (p : α → Program β) : Transition α β :=
  ⟨Program.kernel p, inferInstance⟩

noncomputable def sample (p : Probability β) : Transition α β :=
  ⟨Kernel.const α p.measure, inferInstance⟩

noncomputable def law (p : Transition α β) (a : α) : Probability β :=
  Probability.ofMeasure (p.kernel a)

@[fun_prop] theorem measurable_law (p : Transition α β) (f : γ → α) (hf : Measurable f) :
    Measurable (fun x => (p.law (f x)).measure) := p.kernel.measurable.comp hf

@[simp] theorem compose_identity (p : Transition α β) : p.compose identity = p :=
  Transition.ext (Kernel.id_comp p.kernel)

@[simp] theorem identity_compose (p : Transition α β) : identity.compose p = p :=
  Transition.ext (Kernel.comp_id p.kernel)

theorem compose_assoc (p : Transition α β) (q : Transition β γ) (r : Transition γ δ) :
    (p.compose q).compose r = p.compose (q.compose r) :=
  Transition.ext (Kernel.comp_assoc r.kernel q.kernel p.kernel).symm

theorem map_kernel (p : Transition α β) (f : β → γ) (hf : Measurable f) :
    (p.map f hf).kernel = p.kernel.map f := Kernel.deterministic_comp_eq_map hf p.kernel

@[simp] theorem pure_law (f : α → β) (hf : Measurable f) (a : α) :
    ((pure f hf).law a).measure = Measure.dirac (f a) := rfl

theorem compose_law (p : Transition α β) (q : Transition β γ) (a : α) :
    ((p.compose q).law a).measure =
      (p.law a).measure.bind (fun b => (q.law b).measure) := rfl

/-- A measurable branch; normalization holds on both sides. -/
noncomputable def choose (s : Set α) (hs : MeasurableSet s)
    (yes no : Transition α β) : Transition α β := by
  classical
  exact
    { kernel := ⟨fun a => if a ∈ s then yes.kernel a else no.kernel a,
        Measurable.ite hs yes.kernel.measurable no.kernel.measurable⟩
      normalized := ⟨fun a => by
        change IsProbabilityMeasure (if a ∈ s then yes.kernel a else no.kernel a)
        split <;> infer_instance⟩ }

noncomputable def iterate (steps : Nat → Transition α α) : Nat → Transition α α
  | 0 => identity
  | n + 1 => (iterate steps n).compose (steps n)

/-- A bounded while loop has an explicit finite execution horizon. -/
noncomputable def boundedWhile (fuel : Nat) (guard : Set α)
    (hc : MeasurableSet guard) (step : Transition α α) : Transition α α :=
  match fuel with
  | 0 => identity
  | fuel + 1 => choose guard hc (step.compose (boundedWhile fuel guard hc step)) identity

theorem boundedWhile_stopped (fuel : Nat) (guard : Set α) (hc : MeasurableSet guard)
    (step : Transition α α) (a : α) (ha : a ∉ guard) :
    ((boundedWhile fuel guard hc step).law a).measure = Measure.dirac a := by
  cases fuel <;> simp [boundedWhile, choose, law, identity, Probability.ofMeasure,
    Kernel.id_apply, ha]

noncomputable def normal (mean : α → ℝ) (variance : α → ℝ≥0)
    (hm : Measurable mean) (hv : Measurable variance) : Transition α ℝ :=
  ofFamily (fun a => Probability.normal (mean a) (variance a))
    (Probability.measurable_normal mean variance hm hv)

end Transition
end Stochastic
