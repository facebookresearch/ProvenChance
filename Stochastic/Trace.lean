-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Law
public import Stochastic.Runtime
public import Stochastic.RuntimeLaw

@[expose] public section

namespace Stochastic

/-- Each trace entry records a sampling site, its bound, and its checked index. -/
structure DrawRecord where
  site : Nat
  bound : Nat
  index : Fin bound
  deriving Repr

/-- Arbitrary continuations may use every earlier draw. This conservative
dependency set is refined by `DependentValue` when a smaller set is certified. -/
def DrawRecord.parents (r : DrawRecord) : Finset Nat := Finset.range r.site

theorem DrawRecord.parent_lt (r : DrawRecord) (site : Nat) (h : site ∈ r.parents) :
    site < r.site := Finset.mem_range.mp h

/-- Valid traces have consecutive fresh site numbers and nonempty bounds. -/
def DrawRecord.validFrom (start : Nat) : List DrawRecord → Prop
  | [] => True
  | record :: rest => record.site = start ∧ 0 < record.bound ∧ validFrom (start+1) rest

namespace Program

universe u
variable {α : Type u}

def traced (p : Program α) (start : Nat := 0) : Program (α × List DrawRecord) :=
  match p with
  | .pure a => .pure (a, [])
  | .draw n hn next => .draw n hn (fun i =>
      (traced (next i) (start+1)).map (fun result =>
        (result.1, ⟨start, n, i⟩ :: result.2)))

/-- Instrumentation preserves the algorithm as syntax after erasing its trace. -/
theorem traced_erase (p : Program α) (start : Nat) : (p.traced start).map Prod.fst = p := by
  induction p generalizing start with
  | pure a => rfl
  | draw n hn next ih =>
    simp only [traced, map, draw_bind]
    congr 1
    funext i
    change ((traced (next i) (start+1)).map
      (fun result => (result.1, (⟨start, n, i⟩ : DrawRecord) :: result.2))).map Prod.fst = next i
    rw [map_comp]
    exact ih i (start+1)

theorem traced_law (p : Program α) (start : Nat) :
    (p.traced start).law.map Prod.fst = p.law := by
  rw [← law_map, traced_erase]

theorem traced_support_valid (p : Program α) (start : Nat) (result : α × List DrawRecord)
    (h : result ∈ (p.traced start).law.support) : DrawRecord.validFrom start result.2 := by
  induction p generalizing start result with
  | pure a =>
    simp only [traced, law_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    cases h
    trivial
  | draw n hn next ih =>
    rw [traced, support_draw, Set.mem_iUnion] at h
    obtain ⟨i, hi⟩ := h
    rw [law_map, PMF.mem_support_map_iff] at hi
    obtain ⟨result, hresult, rfl⟩ := hi
    exact ⟨rfl, hn, ih i (start+1) result hresult⟩

theorem traced_run_valid (p : Program α) (start : Nat) (g g' : Generator) (attempts : Nat)
    (result : α × List DrawRecord)
    (h : (p.traced start).run g attempts = .ok (result, g')) :
    DrawRecord.validFrom start result.2 :=
  traced_support_valid p start result (run_supported _ _ _ _ _ h)

/-- Running with tracing preserves the value, success/failure, and final RNG state. -/
theorem traced_run (p : Program α) (start : Nat) (g : Generator) (attempts : Nat) :
    (match (p.traced start).run g attempts with
    | .error e => .error e
    | .ok (result, g') => .ok (result.1, g')) = p.run g attempts := by
  have h := run_map (p.traced start) Prod.fst g attempts
  rw [traced_erase] at h
  cases hr : (p.traced start).run g attempts with
  | error e => simpa only [hr] using h.symm
  | ok result =>
    rcases result with ⟨⟨a, trace⟩, g'⟩
    simpa only [hr] using h.symm

end Program
end Stochastic
