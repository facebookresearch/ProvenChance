-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.GaussianBounds
public import Stochastic.Optional

@[expose] public section

namespace Stochastic.GaussianSampler

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

structure Cell (n : Nat) (radius : ℚ) (site : Fin n) where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper
  width : upper - lower ≤ 2*radius
  lower_cdf : GaussianCDF.cdf lower ≤ (site.val : ℝ) / n
  upper_cdf : ((site.val : ℝ)+1) / n ≤ GaussianCDF.cdf upper

def Cell.value {n : Nat} {radius : ℚ} {site : Fin n} (cell : Cell n radius site) : ℚ :=
  (cell.lower + cell.upper)/2

theorem Cell.error {n : Nat} {radius : ℚ} {site : Fin n}
    (cell : Cell n radius site) (x : ℝ)
    (hx : GaussianCDF.cdf x ∈ UnitUniform.cell site) :
    |(cell.value : ℝ) - x| ≤ (radius : ℝ) := by
  have hlo : (cell.lower : ℝ) ≤ x := GaussianCDF.cdf_strictMono.le_iff_le.mp
    (cell.lower_cdf.trans hx.1)
  have hhi : x ≤ (cell.upper : ℝ) := GaussianCDF.cdf_strictMono.le_iff_le.mp
    (hx.2.le.trans cell.upper_cdf)
  have hw : (cell.upper : ℝ) - cell.lower ≤ 2*(radius : ℝ) := by exact_mod_cast cell.width
  rw [abs_le]
  unfold Cell.value
  push_cast
  constructor <;> linarith

/-- Select brackets using only rational enclosure endpoints. No numerical
comparison with the noncomputable CDF occurs during execution. -/
def bracket {n : Nat} (points : Array GaussianBounds.Point) (site : Fin n) :
    Option (GaussianBounds.Point × GaussianBounds.Point) :=
  let lowTarget : ℚ := (site.val : ℚ) / (n : ℚ)
  let highTarget : ℚ := ((site.val : ℚ) + 1) / (n : ℚ)
  let selected := points.foldl (fun (current : Option GaussianBounds.Point × Option GaussianBounds.Point)
      point =>
    let lower := if point.upper ≤ lowTarget then
      match current.1 with
      | none => some point
      | some previous => if previous.x ≤ point.x then some point else some previous
      else current.1
    let upper := if highTarget ≤ point.lower then
      match current.2 with
      | none => some point
      | some previous => if point.x ≤ previous.x then some point else some previous
      else current.2
    (lower, upper)) (none, none)
  match selected with
  | (some lower, some upper) => some (lower, upper)
  | _ => none

def checkCell {n : Nat} (radius : ℚ) (site : Fin n)
    (bounds : Option (GaussianBounds.Point × GaussianBounds.Point)) : Option (Cell n radius site) :=
  match bounds with
  | none => none
  | some (lower, upper) =>
    if h : lower.x ≤ upper.x ∧ upper.x - lower.x ≤ 2*radius ∧
        lower.upper ≤ (site.val : ℚ)/n ∧ ((site.val : ℚ)+1)/n ≤ upper.lower then
      some
        { lower := lower.x
          upper := upper.x
          ordered := h.1
          width := h.2.1
          lower_cdf := lower.sound.2.trans (by
            have hc := Rat.cast_le (K := ℝ).mpr h.2.2.1
            simpa only [Rat.cast_div, Rat.cast_natCast] using hc)
          upper_cdf := (by
            have hc := Rat.cast_le (K := ℝ).mpr h.2.2.2
            simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using hc :
              ((site.val : ℝ)+1)/n ≤ (upper.lower : ℝ)).trans upper.sound.1 }
    else none

def output {n : Nat} (points : Array GaussianBounds.Point) (radius : ℚ) (site : Fin n) : Option ℚ :=
  (checkCell radius site (bracket points site)).map Cell.value

/-- The bracket array is built once, so repeated samples use constant-time
table access and a few exact rational comparisons. -/
def implementation (n : Nat) (hn : 0 < n) (points : Array GaussianBounds.Point) (radius : ℚ) :
    Program (Option ℚ) :=
  let candidates := Array.ofFn (fun site : Fin n => bracket points site)
  (Program.uniform n hn).map (fun site =>
    (checkCell radius site (candidates[site.val]'(by
      simp only [candidates, Array.size_ofFn]
      exact site.isLt))).map Cell.value)

theorem implementation_eq (n : Nat) (hn : 0 < n) (points : Array GaussianBounds.Point) (radius : ℚ) :
    implementation n hn points radius = (Program.uniform n hn).map (output points radius) := by
  dsimp only [implementation]
  congr 1
  funext site
  dsimp only [output]
  simp only [Array.getElem_ofFn]

theorem output_error {n : Nat} (hn : 0 < n) (points : Array GaussianBounds.Point)
    (radius : ℚ) (x : ℝ) (q : ℚ)
    (hq : output points radius (UnitUniform.index n hn (GaussianCDF.cdf x)) = some q) :
    |(q : ℝ) - x| ≤ (radius : ℝ) := by
  unfold output at hq
  obtain ⟨cell, _, hvalue⟩ := Option.map_eq_some_iff.mp hq
  rw [← hvalue]
  apply cell.error
  rw [← UnitUniform.preimage_cell n hn]
  exact ⟨rfl, (GaussianCDF.cdf_positive x).le, GaussianCDF.cdf_lt_one x⟩

def failureCount (n : Nat) (points : Array GaussianBounds.Point) (radius : ℚ) : Nat :=
  (Finset.univ.filter (fun site : Fin n => none = output points radius site)).card

/-- All unrepresented tails and numerical enclosure failures retain their
exact mass. This is a proved, executable bound, not a fitted tail estimate. -/
theorem failure_mass (n : Nat) (hn : 0 < n) (points : Array GaussianBounds.Point) (radius : ℚ) :
    (implementation n hn points radius).law none = (failureCount n points radius : ENNReal)/n := by
  classical
  rw [implementation_eq, Program.law_map, Program.law_uniform, PMF.map_apply, tsum_fintype]
  simp only [uniformLaw_apply]
  calc
    _ = ∑ site ∈ Finset.univ.filter (fun site : Fin n => none = output points radius site),
        (n : ENNReal)⁻¹ := by
      simp only [Finset.sum_filter]
      congr 1
      funext site
      split_ifs <;> rfl
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, failureCount, div_eq_mul_inv]

theorem index_law (n : Nat) (hn : 0 < n) :
    (gaussianReal 0 (1 : ℝ≥0)).map (fun x => UnitUniform.index n hn (GaussianCDF.cdf x)) =
      (uniformLaw n hn).toMeasure := by
  rw [show (fun x => UnitUniform.index n hn (GaussianCDF.cdf x)) =
      UnitUniform.index n hn ∘ GaussianCDF.cdf from rfl,
    ← Measure.map_map (UnitUniform.measurable_index n hn) GaussianCDF.cdf_measurable,
    GaussianCDF.uniform_law, UnitUniform.index_law]

@[fun_prop] theorem output_measurable (n : Nat) (hn : 0 < n)
    (points : Array GaussianBounds.Point) (radius : ℚ) :
    Measurable (fun x => output points radius (UnitUniform.index n hn (GaussianCDF.cdf x))) := by
  simpa only [Function.comp_def] using
    (Measurable.of_discrete (f := output points radius)).comp
      ((UnitUniform.measurable_index n hn).comp GaussianCDF.cdf_measurable)

@[fun_prop] theorem pair_measurable (n : Nat) (hn : 0 < n)
    (points : Array GaussianBounds.Point) (radius : ℚ) :
    Measurable (fun x => (x, output points radius (UnitUniform.index n hn (GaussianCDF.cdf x)))) := by
  fun_prop

noncomputable def coupling (n : Nat) (hn : 0 < n) (points : Array GaussianBounds.Point) (radius : ℚ) :
    Coupling (Probability.normal 0 1) (Probability.ofProgram (implementation n hn points radius)) where
  joint := (Probability.normal 0 1).map
    (fun x => (x, output points radius (UnitUniform.index n hn (GaussianCDF.cdf x))))
    (pair_measurable n hn points radius)
  fst := by
    rw [Probability.map_measure, Measure.map_map measurable_fst
      (pair_measurable n hn points radius)]
    exact Measure.map_id
  snd := by
    change ((gaussianReal 0 (1 : ℝ≥0)).map
      (fun x => (x, output points radius (UnitUniform.index n hn (GaussianCDF.cdf x))))).map
        Prod.snd = (implementation n hn points radius).law.toMeasure
    rw [Measure.map_map measurable_snd (pair_measurable n hn points radius)]
    change (gaussianReal 0 (1 : ℝ≥0)).map
      (fun x => output points radius (UnitUniform.index n hn (GaussianCDF.cdf x))) =
      (implementation n hn points radius).law.toMeasure
    rw [implementation_eq, Program.law_map, Program.law_uniform,
      ← PMF.toMeasure_map (output points radius) (uniformLaw n hn) (Measurable.of_discrete),
      ← index_law n hn]
    exact (Measure.map_map (Measurable.of_discrete (f := output points radius))
      ((UnitUniform.measurable_index n hn).comp GaussianCDF.cdf_measurable)).symm

noncomputable def request (n : Nat) (hn : 0 < n)
    (points : Array GaussianBounds.Point) (radius : ℚ) : SamplingRequest ℝ (Option ℚ) :=
  ⟨Probability.normal 0 1, implementation n hn points radius, coupling n hn points radius⟩

/-- Successful outputs have a pathwise error certificate in the joint law.
Failures keep their mass and are never silently conditioned away. -/
theorem coupling_error (n : Nat) (hn : 0 < n)
    (points : Array GaussianBounds.Point) (radius : ℚ) :
    ∀ᵐ xy ∂(coupling n hn points radius).joint.measure,
      ∀ q : ℚ, xy.2 = some q → |(q : ℝ) - xy.1| ≤ (radius : ℝ) := by
  change ∀ᵐ xy ∂(gaussianReal 0 (1 : ℝ≥0)).map
    (fun x => (x, output points radius (UnitUniform.index n hn (GaussianCDF.cdf x)))),
      ∀ q : ℚ, xy.2 = some q → |(q : ℝ) - xy.1| ≤ (radius : ℝ)
  rw [ae_map_iff (by stoch_measurability) (by stoch_measurability)]
  exact Filter.Eventually.of_forall (fun x q hq => output_error hn points radius x q hq)

noncomputable def bad (center ε radius : ℝ) : Option ℚ → Prop
  | none => False
  | some q => ε + radius ≤ |(q : ℝ)-center|

/-- A successful numerical deviation transfers to the Gaussian tail. The
failure probability is a separate, exactly quantified event. -/
theorem deviation_transfer (n : Nat) (hn : 0 < n)
    (points : Array GaussianBounds.Point) (radius : ℚ) (center ε : ℝ) :
    (implementation n hn points radius).law.toMeasure {q | bad center ε radius q} ≤
      (gaussianReal 0 (1 : ℝ≥0)) {x | ε ≤ |x-center|} := by
  let c := coupling n hn points radius
  change (Probability.ofProgram (implementation n hn points radius)).measure _ ≤
    (Probability.normal 0 1).measure _
  rw [← c.snd, ← c.fst,
    Measure.map_apply measurable_snd (MeasurableSet.of_discrete),
    Measure.map_apply measurable_fst (by stoch_measurability)]
  apply measure_mono_ae
  filter_upwards [coupling_error n hn points radius] with xy hxy
  intro hbad
  cases hy : xy.2 with
  | none => simp only [Set.mem_preimage, Set.mem_ofPred_eq, hy, bad] at hbad
  | some q =>
    have he := hxy q hy
    change bad center ε radius xy.2 at hbad
    rw [hy] at hbad
    change ε + (radius : ℝ) ≤ |(q : ℝ)-center| at hbad
    change ε ≤ |xy.1-center|
    linarith [abs_sub_le (q : ℝ) xy.1 center]

/-- A coarse quarter-unit reference for small exact-law inspections. The
full-word execution profile uses `GaussianBlocks.standardConfig` instead.
The exact failure mass here is always `failureCount / n`. -/
def defaultPoints : Array GaussianBounds.Point := GaussianBounds.grid (1/64) (by norm_num) 32 192

def standard : Program (Option ℚ) := implementation 64 (by decide) defaultPoints (1/4)

noncomputable def standardRequest : SamplingRequest ℝ (Option ℚ) :=
  request 64 (by decide) defaultPoints (1/4)

end Stochastic.GaussianSampler
