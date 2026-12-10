-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Dependency.Inference
public import Stochastic.Dependency.Conditional

@[expose] public section

namespace Stochastic.DrivenProcess

open MeasureTheory ProbabilityTheory

variable {Base α : Type*} [MeasurableSpace Base] [MeasurableSpace α]

/-- A chronological process whose dependencies are assembled by the same
constructors that define its value. A step may depend on the entire current
state, but the innovation is the next, previously unread coordinate. -/
def state (update : α × Base → α) (hupdate : Measurable update) (initial : α) :
    Nat → DependentValue Base α
  | 0 => DependentValue.constant initial
  | n+1 => ((state update hupdate initial n).zip
      (dependencies% fun tape => tape n)).map update hupdate

@[simp] theorem sites_state (update : α × Base → α) (hupdate : Measurable update)
    (initial : α) (n : Nat) : (state update hupdate initial n).sites = Finset.range n := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
      simp only [state,DependentValue.sites_map,DependentValue.sites_zip,ih]
      change Finset.range n ∪ {n} = Finset.range (n+1)
      rw [Finset.range_add_one,Finset.union_singleton]

def process (update : α × Base → α) (hupdate : Measurable update) (initial : α)
    (n : Nat) : (Nat → Base) → α := (state update hupdate initial n).realize

@[simp] theorem process_zero (update : α × Base → α) (hupdate : Measurable update)
    (initial : α) (tape : Nat → Base) : process update hupdate initial 0 tape = initial := rfl

@[simp] theorem process_succ (update : α × Base → α) (hupdate : Measurable update)
    (initial : α) (n : Nat) (tape : Nat → Base) :
    process update hupdate initial (n+1) tape =
      update (process update hupdate initial n tape,tape n) := rfl

@[fun_prop] theorem process_measurable (update : α × Base → α)
    (hupdate : Measurable update) (initial : α) (n : Nat) :
    Measurable (process update hupdate initial n) := by
  unfold process
  stoch_measurability

/-- Extract the actual, state-dependent transition law from inferred sample
provenance. The only probabilistic premise is the independent-coordinate
product law; the desired transition law is a conclusion. -/
theorem transition_law (update : α × Base → α) (hupdate : Measurable update)
    (initial : α) (n : Nat) (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)] :
    HasCondDistrib (process update hupdate initial (n+1)) (process update hupdate initial n)
      (ConditionalKernel.update (Kernel.const α (μ n)) update) (Measure.infinitePi μ) := by
  change HasCondDistrib
    (fun tape => update ((state update hupdate initial n).realize tape,tape n))
    (state update hupdate initial n).realize _ _
  stoch_conditional

/-- The extracted kernel is Mathlib's regular conditional distribution almost
everywhere, including updates which depend on the observed state. -/
theorem transition_condDistrib [StandardBorelSpace α] [Nonempty α]
    (update : α × Base → α) (hupdate : Measurable update) (initial : α) (n : Nat)
    (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)] :
    condDistrib (process update hupdate initial (n+1)) (process update hupdate initial n)
      (Measure.infinitePi μ) =ᵐ[(Measure.infinitePi μ).map (process update hupdate initial n)]
        ConditionalKernel.update (Kernel.const α (μ n)) update :=
  (transition_law update hupdate initial n μ).ae_eq

end Stochastic.DrivenProcess
