-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
@[expose] public section
namespace Stochastic.CountableOracle
open MeasureTheory Set

/-- A measurable, countably indexed oracle remains measurable under adaptive queries. -/
theorem measurable_query {α ι β : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] [MeasurableSpace β]
    (oracle : α → ι → β) (hOracle : ∀ i, Measurable (fun x => oracle x i))
    (query : α → ι) (hQuery : Measurable query) : Measurable (fun x => oracle x (query x)) := by
  intro s hs
  have he : (fun x => oracle x (query x)) ⁻¹' s =
      ⋃ i, query ⁻¹' {i} ∩ (fun x => oracle x i) ⁻¹' s := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨query x,rfl,hx⟩
    · rintro ⟨i,hi,hx⟩
      simpa only [hi] using hx
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hQuery (measurableSet_singleton i)).inter (hOracle i hs))

/-- A named adaptive query exposes both the oracle and query obligations to
the function-property rule index. -/
def adaptiveQuery {α ι β : Type*} (oracle : α → ι → β) (query : α → ι) : α → β :=
  fun x => oracle x (query x)

@[fun_prop] theorem measurable_adaptiveQuery {α ι β : Type*}
    [MeasurableSpace α] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] [MeasurableSpace β]
    (oracle : α → ι → β) (hOracle : ∀ i, Measurable (fun x => oracle x i))
    (query : α → ι) (hQuery : Measurable query) : Measurable (adaptiveQuery oracle query) :=
  measurable_query oracle hOracle query hQuery

end Stochastic.CountableOracle
