-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Probability
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace Stochastic.Probability

open MeasureTheory ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A regular conditional law for a dependent continuous computation. Equality
holds almost everywhere in the first marginal; no value at a null point is asserted. -/
theorem conditional_joint [StandardBorelSpace β] [Nonempty β]
    (p : Probability α) (next : α → Probability β)
    (hn : Measurable (fun a => (next a).measure)) :
    condDistrib Prod.snd Prod.fst (p.joint next hn).measure =ᵐ[p.measure]
      (⟨fun a => (next a).measure, hn⟩ : Kernel α β) := by
  let κ : Kernel α β := ⟨fun a => (next a).measure, hn⟩
  let _ : IsMarkovKernel κ := ⟨fun a => (next a).normalized⟩
  have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := (p.joint next hn).measure) (κ := κ) measurable_fst measurable_snd
  have hm : (p.joint next hn).measure.map Prod.fst = p.measure := joint_fst p next hn
  rw [hm] at h
  apply h
  change (p.measure ⊗ₘ κ).map (fun x : α × β => (x.1, x.2)) = p.measure ⊗ₘ κ
  exact Measure.map_id

theorem independent_pair (p : Probability α) (q : Probability β) :
    IndepFun Prod.fst Prod.snd (p.pair q).measure :=
  indepFun_prod measurable_id measurable_id

end Stochastic.Probability
