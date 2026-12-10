-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.GaussianSeries
public import Stochastic.Sampling.Certified
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Stochastic.GaussianBlocks

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

/-- One bracket represents a whole interval of uniform integer cells. Its
size does not depend on the number of random bits used by the sampler. -/
structure Block (n : Nat) (radius : ℚ) where
  first : Nat
  last : Nat
  ordered : first ≤ last
  limit : last ≤ n
  lower : ℚ
  upper : ℚ
  ordered_value : lower ≤ upper
  width : upper - lower ≤ 2*radius
  lower_cdf : GaussianCDF.cdf lower ≤ (first : ℝ)/n
  upper_cdf : (last : ℝ)/n ≤ GaussianCDF.cdf upper

def Block.value {n : Nat} {radius : ℚ} (block : Block n radius) : ℚ :=
  (block.lower+block.upper)/2

def Block.cell {n : Nat} {radius : ℚ} (block : Block n radius) (site : Fin n)
    (hl : block.first ≤ site.val) (hu : site.val < block.last) : GaussianSampler.Cell n radius site where
  lower := block.lower
  upper := block.upper
  ordered := block.ordered_value
  width := block.width
  lower_cdf := block.lower_cdf.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hl) (by positivity))
  upper_cdf := (div_le_div_of_nonneg_right
    (show (site.val : ℝ)+1 ≤ block.last by exact_mod_cast (Nat.succ_le_iff.mpr hu))
    (by positivity)).trans block.upper_cdf

def lookup {n : Nat} {radius : ℚ} : List (Block n radius) → Fin n → Option ℚ
  | [], _ => none
  | block :: rest, site =>
    if block.first ≤ site.val ∧ site.val < block.last then some block.value
    else lookup rest site

def covered {n : Nat} {radius : ℚ} : List (Block n radius) → Finset Nat
  | [] => ∅
  | block :: rest => Finset.Ico block.first block.last ∪ covered rest

def lengthSum {n : Nat} {radius : ℚ} : List (Block n radius) → Nat
  | [] => 0
  | block :: rest => (block.last-block.first) + lengthSum rest

theorem mem_covered {n : Nat} {radius : ℚ} (blocks : List (Block n radius)) (i : Nat) :
    i ∈ covered blocks ↔ ∃ block ∈ blocks, block.first ≤ i ∧ i < block.last := by
  induction blocks with
  | nil => simp [covered]
  | cons block rest ih => simp [covered, ih, Finset.mem_Ico, or_and_right, exists_or]

theorem lookup_none {n : Nat} {radius : ℚ} (blocks : List (Block n radius)) (site : Fin n) :
    lookup blocks site = none ↔ site.val ∉ covered blocks := by
  induction blocks with
  | nil => simp [lookup, covered]
  | cons block rest ih =>
    by_cases h : block.first ≤ site.val ∧ site.val < block.last
    · simp [lookup, h, covered, Finset.mem_Ico]
    · simp [lookup, h, covered, Finset.mem_Ico, ih]

theorem lookup_some {n : Nat} {radius : ℚ} (blocks : List (Block n radius)) (site : Fin n) (q : ℚ)
    (h : lookup blocks site = some q) :
    ∃ block ∈ blocks, block.first ≤ site.val ∧ site.val < block.last ∧ block.value = q := by
  induction blocks with
  | nil => contradiction
  | cons block rest ih =>
    by_cases hb : block.first ≤ site.val ∧ site.val < block.last
    · simp only [lookup, ite_eq_left hb, Option.some.injEq] at h
      exact ⟨block, List.mem_cons_self, hb.1, hb.2, h⟩
    · simp only [lookup, ite_eq_right hb] at h
      obtain ⟨b, hm, hl, hu, hv⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem block hm, hl, hu, hv⟩

theorem covered_subset {n : Nat} {radius : ℚ} (blocks : List (Block n radius)) :
    covered blocks ⊆ Finset.range n := by
  intro i hi
  obtain ⟨block, _, _, hu⟩ := (mem_covered blocks i).mp hi
  exact Finset.mem_range.mpr (hu.trans_le block.limit)

theorem covered_card {n : Nat} {radius : ℚ} (blocks : List (Block n radius))
    (h : blocks.Pairwise (fun a b => b.last ≤ a.first)) :
    (covered blocks).card = lengthSum blocks := by
  induction blocks with
  | nil => simp [covered, lengthSum]
  | cons block rest ih =>
    obtain ⟨hb, hr⟩ := List.pairwise_cons.mp h
    have hd : Disjoint (Finset.Ico block.first block.last) (covered rest) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      obtain ⟨other, hm, _, hu⟩ := (mem_covered rest i).mp hj
      have ho := hb other hm
      have hl := (Finset.mem_Ico.mp hi).1
      omega
    rw [covered, Finset.card_union_of_disjoint hd, Nat.card_Ico, ih hr]
    rfl

/-- Entries are stored in reverse order. The order proof prevents double
counting and makes the exact uncovered mass computable in table size. -/
structure Table (n : Nat) (radius : ℚ) where
  entries : List (Block n radius)
  endIndex : Nat
  ordered : entries.Pairwise (fun a b => b.last ≤ a.first)
  below : ∀ block ∈ entries, block.last ≤ endIndex

def empty (n : Nat) (radius : ℚ) : Table n radius where
  entries := []
  endIndex := 0
  ordered := List.Pairwise.nil
  below := by simp

def append {n : Nat} {radius : ℚ} (table : Table n radius) (block : Block n radius)
    (h : table.endIndex ≤ block.first) : Table n radius where
  entries := block :: table.entries
  endIndex := block.last
  ordered := List.pairwise_cons.mpr
    ⟨fun other hm => (table.below other hm).trans h, table.ordered⟩
  below := by
    intro other hm
    rcases List.mem_cons.mp hm with he | hm
    · subst other
      exact le_rfl
    · exact (table.below other hm).trans (h.trans block.ordered)

/-- Rational guards validate both the integer rounding and the CDF brackets.
Ceiling and floor are implementation choices; soundness does not rely on an
unchecked numerical conversion. -/
def addBracket {n : Nat} {radius : ℚ} (table : Table n radius)
    (lower upper : GaussianBounds.Point) : Table n radius :=
  let first := max table.endIndex (Int.ceil ((n : ℚ)*lower.upper)).toNat
  let last := min n (Int.floor ((n : ℚ)*upper.lower)).toNat
  if h : first < last ∧ last ≤ n ∧ lower.x ≤ upper.x ∧ upper.x-lower.x ≤ 2*radius ∧
      lower.upper ≤ (first : ℚ)/n ∧ (last : ℚ)/n ≤ upper.lower then
    append table
      { first := first
        last := last
        ordered := h.1.le
        limit := h.2.1
        lower := lower.x
        upper := upper.x
        ordered_value := h.2.2.1
        width := h.2.2.2.1
        lower_cdf := lower.sound.2.trans (by
          have hc := Rat.cast_le (K := ℝ).mpr h.2.2.2.2.1
          simpa only [Rat.cast_div, Rat.cast_natCast] using hc)
        upper_cdf := (by
          have hc := Rat.cast_le (K := ℝ).mpr h.2.2.2.2.2
          simpa only [Rat.cast_div, Rat.cast_natCast] using hc :
            (last : ℝ)/n ≤ (upper.lower : ℝ)).trans upper.sound.1 }
      (le_max_left _ _)
  else table

/-- Each adjacent pair of certified points supplies a candidate bracket. A
larger radius can be supplied by passing a coarser point grid. -/
def fromPoints (n : Nat) (radius : ℚ) (points : Array GaussianBounds.Point) : Table n radius :=
  ((points.foldl (fun (state : Option GaussianBounds.Point × Table n radius) point =>
      match state.1 with
      | none => (some point, state.2)
      | some previous => (some point, addBracket state.2 previous point)) (none, empty n radius)).2)

def output {n : Nat} {radius : ℚ} (table : Table n radius) (site : Fin n) : Option ℚ :=
  lookup table.entries site

def implementation (n : Nat) (hn : 0 < n) (radius : ℚ) (table : Table n radius) : Program (Option ℚ) :=
  (Program.uniform n hn).map (output table)

def failureCount {n : Nat} {radius : ℚ} (table : Table n radius) : Nat :=
  n - lengthSum table.entries

theorem failure_count {n : Nat} {radius : ℚ} (table : Table n radius) :
    (Finset.univ.filter (fun site : Fin n => none = output table site)).card = failureCount table := by
  classical
  let success := Finset.univ.filter (fun site : Fin n => site.val ∈ covered table.entries)
  have himage : success.image Fin.val = covered table.entries := by
    ext i
    constructor
    · intro hi
      obtain ⟨site, hs, he⟩ := Finset.mem_image.mp hi
      simpa only [← he] using (Finset.mem_filter.mp hs).2
    · intro hi
      have hn := Finset.mem_range.mp (covered_subset table.entries hi)
      exact Finset.mem_image.mpr ⟨⟨i, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hc : success.card = lengthSum table.entries := by
    rw [← Finset.card_image_of_injective success Fin.val_injective, himage,
      covered_card table.entries table.ordered]
  have he : Finset.univ.filter (fun site : Fin n => none = output table site) = successᶜ := by
    ext site
    simp only [success, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    change (none = lookup table.entries site) ↔ site.val ∉ covered table.entries
    rw [eq_comm, lookup_none]
  rw [he, Finset.card_compl, Fintype.card_fin, hc]
  rfl

theorem failure_mass (n : Nat) (hn : 0 < n) (radius : ℚ) (table : Table n radius) :
    (implementation n hn radius table).law none = (failureCount table : ENNReal)/n := by
  classical
  rw [implementation, Program.law_map, Program.law_uniform, PMF.map_apply, tsum_fintype]
  simp only [uniformLaw_apply]
  calc
    _ = ∑ site ∈ Finset.univ.filter (fun site : Fin n => none = output table site),
        (n : ENNReal)⁻¹ := by
      simp only [Finset.sum_filter]
      congr 1
      funext site
      split_ifs <;> rfl
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, failure_count, div_eq_mul_inv]

/-- A failure allowance selected before sampling. Setup checks its exact
rational mass and returns no profile if the requested bound is unattainable. -/
structure CertifiedTable (n : Nat) (radius : ℚ) where
  table : Table n radius
  allowance : ℚ
  radius_nonneg : 0 ≤ radius
  allowance_nonneg : 0 ≤ allowance
  allowance_le_one : allowance ≤ 1
  bound : (failureCount table : ℚ)/n ≤ allowance

def Table.withFailureBudget {n : Nat} {radius : ℚ} (table : Table n radius) (allowance : ℚ) :
    Option (CertifiedTable n radius) :=
  if h : 0 ≤ radius ∧ 0 ≤ allowance ∧ allowance ≤ 1 ∧
      (failureCount table : ℚ)/n ≤ allowance then
    some ⟨table, allowance, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else none

theorem negative_radius_rejected {n : Nat} (radius allowance : ℚ)
    (table : Table n radius) (hr : radius < 0) :
    table.withFailureBudget allowance = none := by
  simp only [Table.withFailureBudget]
  split
  · have hnonneg : 0 ≤ radius := ‹0 ≤ radius ∧ _›.1
    exact False.elim (not_le_of_gt hr hnonneg)
  · rfl

theorem certified_failure_mass {n : Nat} {radius : ℚ} (hn : 0 < n)
    (profile : CertifiedTable n radius) :
    (implementation n hn radius profile.table).law none ≤ ENNReal.ofReal profile.allowance := by
  rw [failure_mass]
  have hb : (failureCount profile.table : ℝ)/(n : ℝ) ≤ (profile.allowance : ℝ) := by
    have hc := Rat.cast_le (K := ℝ).mpr profile.bound
    simpa only [Rat.cast_div, Rat.cast_natCast] using hc
  have he := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at he
  exact he

theorem output_error {n : Nat} {radius : ℚ} (hn : 0 < n) (table : Table n radius)
    (x : ℝ) (q : ℚ)
    (h : output table (UnitUniform.index n hn (GaussianCDF.cdf x)) = some q) :
    |(q : ℝ)-x| ≤ (radius : ℝ) := by
  obtain ⟨block, _, hl, hu, hv⟩ := lookup_some table.entries _ q h
  rw [← hv]
  apply (block.cell _ hl hu).error
  rw [← UnitUniform.preimage_cell n hn]
  exact ⟨rfl, (GaussianCDF.cdf_positive x).le, GaussianCDF.cdf_lt_one x⟩

@[fun_prop] theorem output_measurable {n : Nat} {radius : ℚ}
    (hn : 0 < n) (table : Table n radius) :
    Measurable (fun x => output table (UnitUniform.index n hn (GaussianCDF.cdf x))) := by
  exact (Measurable.of_discrete (f := output table)).comp
    ((UnitUniform.measurable_index n hn).comp GaussianCDF.cdf_measurable)

@[fun_prop] theorem pair_measurable {n : Nat} {radius : ℚ}
    (hn : 0 < n) (table : Table n radius) :
    Measurable (fun x => (x, output table (UnitUniform.index n hn (GaussianCDF.cdf x)))) := by
  fun_prop

noncomputable def coupling (n : Nat) (hn : 0 < n) (radius : ℚ) (table : Table n radius) :
    Coupling (Probability.normal 0 1) (Probability.ofProgram (implementation n hn radius table)) where
  joint := (Probability.normal 0 1).map
    (fun x => (x, output table (UnitUniform.index n hn (GaussianCDF.cdf x))))
    (pair_measurable hn table)
  fst := by
    rw [Probability.map_measure, Measure.map_map measurable_fst (pair_measurable hn table)]
    exact Measure.map_id
  snd := by
    change ((gaussianReal 0 (1 : ℝ≥0)).map
      (fun x => (x, output table (UnitUniform.index n hn (GaussianCDF.cdf x))))).map Prod.snd =
        (implementation n hn radius table).law.toMeasure
    rw [Measure.map_map measurable_snd (pair_measurable hn table)]
    change (gaussianReal 0 (1 : ℝ≥0)).map
      (fun x => output table (UnitUniform.index n hn (GaussianCDF.cdf x))) =
        (implementation n hn radius table).law.toMeasure
    rw [implementation, Program.law_map, Program.law_uniform,
      ← PMF.toMeasure_map (output table) (uniformLaw n hn) (Measurable.of_discrete),
      ← GaussianSampler.index_law n hn]
    exact (Measure.map_map (Measurable.of_discrete (f := output table))
      ((UnitUniform.measurable_index n hn).comp GaussianCDF.cdf_measurable)).symm

theorem coupling_error (n : Nat) (hn : 0 < n) (radius : ℚ) (table : Table n radius) :
    ∀ᵐ xy ∂(coupling n hn radius table).joint.measure,
      ∀ q : ℚ, xy.2 = some q → |(q : ℝ)-xy.1| ≤ (radius : ℝ) := by
  change ∀ᵐ xy ∂(gaussianReal 0 (1 : ℝ≥0)).map
    (fun x => (x, output table (UnitUniform.index n hn (GaussianCDF.cdf x)))),
      ∀ q : ℚ, xy.2 = some q → |(q : ℝ)-xy.1| ≤ (radius : ℝ)
  rw [ae_map_iff (by stoch_measurability) (by stoch_measurability)]
  exact Filter.Eventually.of_forall (fun x q hq => output_error hn table x q hq)

def sampler (n : Nat) (hn : 0 < n) (radius : ℚ) (table : Table n radius) :
    Sampler (Probability.normal 0 1)
      (fun x q => ∀ value : ℚ, q = some value → |(value : ℝ)-x| ≤ (radius : ℝ)) where
  program := implementation n hn radius table
  measurable_relation := by stoch_measurability
  certificate := ⟨coupling n hn radius table, coupling_error n hn radius table⟩

/-- Configuration is cheap. Building its certified table is an explicit setup
operation; importing this module does not evaluate a transcendental grid. -/
structure Config where
  cells : Nat
  positive : 0 < cells
  terms : Nat
  points : Nat
  step : ℚ
  radius : ℚ

def Config.build (config : Config) : Table config.cells config.radius :=
  fromPoints config.cells config.radius (GaussianSeries.grid config.terms config.points config.step)

def standardConfig : Config where
  cells := UInt64.size
  positive := by decide
  terms := 160
  points := 512
  step := 1/64
  radius := 1/128

end Stochastic.GaussianBlocks

namespace Stochastic.Sampler

/-- The standard executable normal source accepts a sparse table whose failure
allowance was checked at setup. Its 64-bit index consumes one complete word. -/
@[macro_inline] def standardNormal
    (profile : GaussianBlocks.CertifiedTable UInt64.size (1/128)) :
    PartialSampler (Probability.normal 0 1)
      (fun x q => ∀ value : ℚ, q = some value → |(value : ℝ)-x| ≤ ((1/128 : ℚ) : ℝ))
      (ENNReal.ofReal (profile.allowance : ℝ)) where
  toSampler := GaussianBlocks.sampler UInt64.size (by decide) (1/128) profile.table
  failure_bound := GaussianBlocks.certified_failure_mass (by decide) profile

end Stochastic.Sampler
