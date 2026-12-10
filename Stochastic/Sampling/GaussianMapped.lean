-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.GaussianBlocks
public import Stochastic.Sampling.GaussianFloat

@[expose] public section

namespace Stochastic.GaussianBlocks

open MeasureTheory
open scoped ENNReal BigOperators

def Table.filter {n : Nat} {radius : ℚ} (table : Table n radius)
    (predicate : Block n radius → Bool) : Table n radius where
  entries := table.entries.filter predicate
  endIndex := table.endIndex
  ordered := table.ordered.filter predicate
  below := fun block hm => table.below block (List.mem_filter.mp hm).1

theorem covered_filter_subset {n : Nat} {radius : ℚ} (blocks : List (Block n radius))
    (predicate : Block n radius → Bool) : covered (blocks.filter predicate) ⊆ covered blocks := by
  intro i hi
  obtain ⟨block, hm, hl, hu⟩ := (mem_covered _ i).mp hi
  exact (mem_covered blocks i).mpr ⟨block, (List.mem_filter.mp hm).1, hl, hu⟩

theorem lookup_bind_none {n : Nat} {radius : ℚ} {α : Type*} (blocks : List (Block n radius))
    (h : blocks.Pairwise (fun a b => b.last ≤ a.first)) (g : ℚ → Option α) (site : Fin n) :
    (lookup blocks site).bind g = none ↔
      site.val ∉ covered (blocks.filter (fun block => (g block.value).isSome)) := by
  induction blocks with
  | nil => simp [lookup, covered]
  | cons block rest ih =>
    obtain ⟨ho, hr⟩ := List.pairwise_cons.mp h
    by_cases hb : block.first ≤ site.val ∧ site.val < block.last
    · have hn : site.val ∉ covered rest := by
        intro hm
        obtain ⟨other, hm, _, hu⟩ := (mem_covered rest site.val).mp hm
        have hh := ho other hm
        omega
      have hf : site.val ∉ covered (rest.filter (fun b => (g b.value).isSome)) :=
        fun hm => hn (covered_filter_subset rest _ hm)
      cases hg : g block.value <;>
        simp [lookup, hb, hg, covered, Finset.mem_Ico, hf]
    · cases hg : g block.value <;>
        simp [lookup, hb, hg, covered, Finset.mem_Ico, ih hr]

/-- Surviving interval lengths account for arithmetic conversion failures.
This computation visits each bracket once, never each random cell. -/
def mappedFailureCount {n : Nat} {radius : ℚ} {α : Type*}
    (table : Table n radius) (g : ℚ → Option α) : Nat :=
  failureCount (table.filter (fun block => (g block.value).isSome))

theorem mapped_failure_count {n : Nat} {radius : ℚ} {α : Type*}
    (table : Table n radius) (g : ℚ → Option α) :
    (Finset.univ.filter (fun site : Fin n => none = (output table site).bind g)).card =
      mappedFailureCount table g := by
  classical
  let filtered := table.filter (fun block => (g block.value).isSome)
  have he : Finset.univ.filter (fun site : Fin n => none = (output table site).bind g) =
      Finset.univ.filter (fun site => none = output filtered site) := by
    ext site
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hh : (lookup table.entries site).bind g = none ↔ lookup filtered.entries site = none :=
      (lookup_bind_none table.entries table.ordered g site).trans
        (lookup_none filtered.entries site).symm
    exact eq_comm.trans (hh.trans eq_comm)
  rw [he, failure_count]
  rfl

theorem mapped_failure_mass {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : Nat) (hn : 0 < n) (radius : ℚ) (table : Table n radius) (g : ℚ → Option α) :
    ((implementation n hn radius table).map (fun value => value.bind g)).law none =
      (mappedFailureCount table g : ENNReal)/n := by
  classical
  rw [implementation, Program.map_comp, Program.law_map, Program.law_uniform,
    PMF.map_apply, tsum_fintype]
  simp only [uniformLaw_apply, Function.comp_def]
  calc
    _ = ∑ site ∈ Finset.univ.filter (fun site : Fin n => none = (output table site).bind g),
        (n : ENNReal)⁻¹ := by
      simp only [Finset.sum_filter]
      congr 1
      funext site
      split_ifs <;> rfl
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mapped_failure_count, div_eq_mul_inv]

/-- Exact Float failure mass includes uncovered Gaussian cells and actual
IEEE conversion or overflow failures. Zero scale has a separate constant law. -/
theorem float_failure_mass (mean scale : Input.Number) (hs : scale.rational ≠ 0)
    (n : Nat) (hn : 0 < n) (radius : ℚ) (table : Table n radius) :
    (GaussianFloat.fromSampler mean scale radius (sampler n hn radius table)).program.law none =
      (mappedFailureCount table (fun q => Numeric.certify (GaussianFloat.affineNumber mean scale q)) :
        ENNReal)/n := by
  simp only [GaussianFloat.fromSampler, dite_eq_right hs, Sampler.map_native, sampler]
  exact mapped_failure_mass n hn radius table _

theorem affine_failure_mass (mean scale : Input.Number) (hs : scale.rational ≠ 0)
    (n : Nat) (hn : 0 < n) (radius : ℚ) (table : Table n radius) :
    (GaussianFloat.affineSampler mean scale radius (sampler n hn radius table)).program.law none =
      (mappedFailureCount table (fun q => Numeric.certify (GaussianFloat.affineNumber mean scale q)) :
        ENNReal)/n := by
  rw [GaussianFloat.affine_program]
  exact float_failure_mass mean scale hs n hn radius table

end Stochastic.GaussianBlocks
