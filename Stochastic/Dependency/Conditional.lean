-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Dependency.Symbolic
public import Stochastic.Conditional
public import Stochastic.Measurability
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

/-! Conditional-law extraction from recorded sampling footprints. The
judgment is the defining joint-measure factorization, not a postulated
conditional independence property. On standard Borel output spaces it
identifies Mathlib's regular conditional distribution almost everywhere.
-/

namespace Stochastic

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ConditionalKernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Retain the observed history and apply a measurable update to its fresh
innovation. This kernel can depend on the history; it is not `Kernel.const`. -/
noncomputable def update (kernel : Kernel α β) (f : α × β → γ) : Kernel α γ :=
  (Kernel.id ×ₖ kernel).map f

instance (kernel : Kernel α β) [IsSFiniteKernel kernel] (f : α × β → γ) :
    IsSFiniteKernel (update kernel f) := by
  unfold update
  infer_instance

instance (kernel : Kernel α β) [IsFiniteKernel kernel] (f : α × β → γ) :
    IsFiniteKernel (update kernel f) := by
  unfold update
  infer_instance

theorem update_apply (kernel : Kernel α β) [IsSFiniteKernel kernel]
    (f : α × β → γ) (hf : Measurable f) (a : α) :
    update kernel f a = (kernel a).map (fun b => f (a,b)) := by
  have hfa : Measurable (fun b : β => f (a,b)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  ext s hs
  rw [update, Kernel.map_apply' _ hf _ hs,
    Kernel.id_prod_apply' _ _ (hf hs), Measure.map_apply hfa hs]
  rfl

theorem compProd_update_map (μ : Measure α) [SFinite μ]
    (kernel : Kernel α β) [IsSFiniteKernel kernel]
    (f : α × β → γ) (hf : Measurable f) :
    (μ ⊗ₘ kernel).map (fun pair => (pair.1,f pair)) = μ ⊗ₘ update kernel f := by
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hf) hs,
    Measure.compProd_apply ((measurable_fst.prodMk hf) hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro a
  have hfa : Measurable (fun b : β => f (a,b)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hsection : MeasurableSet (Prod.mk a ⁻¹' s) :=
    (measurable_const.prodMk measurable_id) hs
  rw [update_apply kernel f hf a, Measure.map_apply hfa hsection]
  rfl

theorem update_markov (kernel : Kernel α β) [IsMarkovKernel kernel]
    (f : α × β → γ) (hf : Measurable f) : IsMarkovKernel (update kernel f) :=
  Kernel.IsMarkovKernel.map _ hf

end ConditionalKernel

structure HasCondDistrib {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (value : Ω → β) (history : Ω → α) (kernel : Kernel α β) (law : Measure Ω) : Prop where
  measurable_history : Measurable history
  measurable_value : Measurable value
  joint : law.map (fun tape => (history tape,value tape)) = law.map history ⊗ₘ kernel

namespace HasCondDistrib

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {value : Ω → β} {history : Ω → α} {law : Measure Ω} [IsFiniteMeasure law]

theorem of_independent (hv : Measurable value) (hh : Measurable history)
    (hi : IndepFun value history law) :
    HasCondDistrib value history (Kernel.const α (law.map value)) law := by
  refine ⟨hh,hv,?_⟩
  rw [Measure.compProd_const]
  exact hi.symm.map_prod_eq_prod_map_map hh.aemeasurable hv.aemeasurable

theorem ae_eq [StandardBorelSpace β] [Nonempty β] {kernel : Kernel α β} [IsFiniteKernel kernel]
    (h : HasCondDistrib value history kernel law) :
    condDistrib value history law =ᵐ[law.map history] kernel :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    h.measurable_history h.measurable_value h.joint

/-- Derive a history-dependent conditional law by measurable deterministic
postprocessing of a conditional innovation. The proof transports the complete
joint law, rather than assuming the desired transition kernel. -/
theorem map {γ : Type*} [MeasurableSpace γ] {kernel : Kernel α β} [IsSFiniteKernel kernel]
    (h : HasCondDistrib value history kernel law) (f : α × β → γ) (hf : Measurable f) :
    HasCondDistrib (fun tape => f (history tape,value tape)) history
      (ConditionalKernel.update kernel f) law := by
  refine ⟨h.measurable_history,
    hf.comp (h.measurable_history.prodMk h.measurable_value), ?_⟩
  rw [← ConditionalKernel.compProd_update_map (law.map history) kernel f hf,
    ← h.joint, Measure.map_map (measurable_fst.prodMk hf)
      (h.measurable_history.prodMk h.measurable_value)]
  rfl

end HasCondDistrib

namespace DependentValue

variable {Base α β γ : Type*} [MeasurableSpace Base] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace γ]

theorem conditional (value : DependentValue Base β) (history : DependentValue Base α)
    (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)]
    (h : Disjoint value.sites history.sites) :
    HasCondDistrib value.realize history.realize
      (Kernel.const α ((Measure.infinitePi μ).map value.realize)) (Measure.infinitePi μ) :=
  HasCondDistrib.of_independent value.measurable_realize history.measurable_realize
    (value.independent history μ h)

theorem transition (history : DependentValue Base α) (innovation : DependentValue Base β)
    (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)]
    (f : α × β → γ) (hf : Measurable f) (h : Disjoint innovation.sites history.sites) :
    HasCondDistrib (fun tape => f (history.realize tape,innovation.realize tape)) history.realize
      (ConditionalKernel.update (Kernel.const α ((Measure.infinitePi μ).map innovation.realize)) f)
      (Measure.infinitePi μ) :=
  (innovation.conditional history μ h).map f hf

/-- The current marginal of a fresh coordinate is derived from the product
measure, so callers supply only the update's measurability and freshness. -/
theorem transition_sample (history : DependentValue Base α) (site : Nat)
    (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)]
    (f : α × Base → β) (hf : Measurable f) (h : site ∉ history.sites) :
    HasCondDistrib (fun tape => f (history.realize tape,tape site)) history.realize
      (ConditionalKernel.update (Kernel.const α (μ site)) f) (Measure.infinitePi μ) := by
  have result := history.transition (DependentValue.sample site) μ f hf
    (Finset.disjoint_singleton_left.mpr h)
  simp only [DependentValue.realize_sample] at result
  have hmap : (Measure.infinitePi μ).map (DependentValue.sample (Base := Base) site).realize = μ site :=
    (measurePreserving_eval_infinitePi μ site).map_eq
  rw [hmap] at result
  exact result

end DependentValue

namespace FootprintValue

variable {Base α β : Type*} [MeasurableSpace Base] [MeasurableSpace α] [MeasurableSpace β]

/-- A disjoint footprint is enough to extract a fresh conditional kernel;
the kernel is derived from the complete coordinate-product law. -/
theorem conditional (value : FootprintValue Base β) (history : FootprintValue Base α)
    (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)]
    (h : Disjoint value.sites history.sites) :
    HasCondDistrib value.realize history.realize
      (Kernel.const α ((Measure.infinitePi μ).map value.realize)) (Measure.infinitePi μ) :=
  HasCondDistrib.of_independent value.measurable_realize history.measurable_realize
    (value.independent history μ h)

theorem transition {γ : Type*} [MeasurableSpace γ]
    (history : FootprintValue Base α) (innovation : FootprintValue Base β)
    (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)]
    (f : α × β → γ) (hf : Measurable f) (h : Disjoint innovation.sites history.sites) :
    HasCondDistrib (fun tape => f (history.realize tape,innovation.realize tape)) history.realize
      (ConditionalKernel.update (Kernel.const α ((Measure.infinitePi μ).map innovation.realize)) f)
      (Measure.infinitePi μ) :=
  (innovation.conditional history μ h).map f hf

def coordinate (Base : Type*) [MeasurableSpace Base] (n : Nat) : FootprintValue Base Base where
  sites := {n}
  evaluate tape := tape ⟨n,by simp⟩
  measurable_evaluate := measurable_pi_apply _

def history (Base : Type*) [MeasurableSpace Base] (n : Nat) : FootprintValue Base (Fin n → Base) where
  sites := Set.Iio n
  evaluate tape i := tape ⟨i.val,i.isLt⟩
  measurable_evaluate := Measurable.of_eval (fun _ => measurable_pi_apply _)

theorem coordinate_realize (n : Nat) (tape : Nat → Base) :
    (coordinate Base n).realize tape = tape n := rfl

theorem history_realize (n : Nat) (tape : Nat → Base) :
    (history Base n).realize tape = fun i => tape i.val := rfl

theorem fresh_history (n : Nat) (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)] :
    IndepFun (fun tape : Nat → Base => tape n)
      (fun tape (i : Fin n) => tape i.val) (Measure.infinitePi μ) := by
  apply (coordinate Base n).independent (history Base n) μ
  simp only [coordinate,history,Set.disjoint_singleton_left,Set.mem_Iio,not_lt,le_refl]

theorem fresh_history_conditional (n : Nat) (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)] :
    HasCondDistrib (fun tape : Nat → Base => tape n) (fun tape (i : Fin n) => tape i.val)
      (Kernel.const (Fin n → Base) ((Measure.infinitePi μ).map (fun tape => tape n)))
      (Measure.infinitePi μ) := by
  apply (coordinate Base n).conditional (history Base n) μ
  simp only [coordinate,history,Set.disjoint_singleton_left,Set.mem_Iio,not_lt,le_refl]

theorem fresh_history_kernel (n : Nat) (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)] :
    HasCondDistrib (fun tape : Nat → Base => tape n) (fun tape (i : Fin n) => tape i.val)
      (Kernel.const (Fin n → Base) (μ n)) (Measure.infinitePi μ) := by
  have h := fresh_history_conditional n μ
  rw [(measurePreserving_eval_infinitePi μ n).map_eq] at h
  exact h

theorem fresh_history_condDistrib [StandardBorelSpace Base] [Nonempty Base]
    (n : Nat) (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)] :
    condDistrib (fun tape : Nat → Base => tape n) (fun tape (i : Fin n) => tape i.val)
      (Measure.infinitePi μ) =ᵐ[(Measure.infinitePi μ).map (fun tape (i : Fin n) => tape i.val)]
        Kernel.const (Fin n → Base) (μ n) :=
  (fresh_history_kernel n μ).ae_eq

theorem fresh_history_comap (n : Nat) (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)] :
    Indep ((inferInstance : MeasurableSpace Base).comap (fun tape : Nat → Base => tape n))
      ((inferInstance : MeasurableSpace (Fin n → Base)).comap
        (fun tape : Nat → Base => fun i : Fin n => tape i.val)) (Measure.infinitePi μ) := by
  exact (IndepFun_iff_Indep _ _ _).mp (fresh_history n μ)

end FootprintValue

/-- Extract fresh and history-dependent transition kernels from recorded
footprints. Measurability and symbolic freshness remain checked obligations. -/
macro "stoch_conditional" : tactic =>
  `(tactic| first
    | (apply Stochastic.DependentValue.transition_sample <;>
        first | stoch_sites | stoch_measurability)
    | (apply Stochastic.DependentValue.transition <;>
        first | stoch_sites | stoch_measurability)
    | (apply Stochastic.FootprintValue.transition <;>
        first | stoch_sites | stoch_measurability)
    | (apply Stochastic.DependentValue.conditional <;> stoch_sites)
    | (apply Stochastic.FootprintValue.conditional <;> stoch_sites))

end Stochastic
