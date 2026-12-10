-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Dependency

@[expose] public section

/-!
# Symbolic, possibly infinite sampling footprints

The evaluator is restricted to the stated set of coordinates, and carries its
measurability proof. Independence follows from disjoint sets under an actual
product measure. The theorem does not apply to arbitrary PRNG streams or to
adaptive indices depending on unrecorded samples.
-/

namespace Stochastic

structure FootprintValue (Base α : Type*) [MeasurableSpace Base] [MeasurableSpace α] where
  sites : Set Nat
  evaluate : (sites → Base) → α
  measurable_evaluate : Measurable evaluate

namespace FootprintValue

variable {Base α β : Type*} [MeasurableSpace Base] [MeasurableSpace α] [MeasurableSpace β]

def realize (value : FootprintValue Base α) (tape : Nat → Base) : α :=
  value.evaluate (fun i => tape i)

@[fun_prop] theorem measurable_realize (value : FootprintValue Base α) : Measurable value.realize :=
  value.measurable_evaluate.comp (Measurable.of_eval (fun _ => measurable_pi_apply _))

def map (value : FootprintValue Base α) (f : α → β) (hf : Measurable f) :
    FootprintValue Base β := ⟨value.sites, f ∘ value.evaluate, hf.comp value.measurable_evaluate⟩

/-- Arbitrary measurable functions of disjoint coordinate sets, including
infinite sets, are independent under the supplied independent-coordinate law. -/
theorem independent (left : FootprintValue Base α) (right : FootprintValue Base β)
    (μ : Nat → MeasureTheory.Measure Base) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    (h : Disjoint left.sites right.sites) :
    ProbabilityTheory.IndepFun left.realize right.realize (MeasureTheory.Measure.infinitePi μ) := by
  have hi : ProbabilityTheory.iIndepFun (fun i (tape : Nat → Base) => tape i)
      (MeasureTheory.Measure.infinitePi μ) :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ => measurable_id)
  exact (hi.indepFun_set left.sites right.sites h (fun i => measurable_pi_apply i)).comp
    left.measurable_evaluate right.measurable_evaluate

end FootprintValue

/-- The set-footprint variant also accepts infinite disjoint coordinate sets. -/
macro "stoch_set_independence" : tactic =>
  `(tactic| apply Stochastic.FootprintValue.independent <;> stoch_sites)

end Stochastic
