-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEESigned.Grid
public import Stochastic.Sampling.Gaussian.FastEnclosure
public import Stochastic.Sampling.GatedCDFLaw
public import Stochastic.Randomness.EntropyBits
@[expose] public section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
namespace Stochastic.GaussianQuantile
open MeasureTheory ProbabilityTheory PartialCDFSearch
open scoped ENNReal NNReal
abbrev cells := Numeric.IEEESigned.cells

noncomputable def cut (i : Nat) : ℝ :=
  if i=0 then 0 else if cells ≤ i then 1 else GaussianCDF.cdf (Numeric.IEEESigned.midpoint i)

theorem cut_monotone : Monotone cut := by
  intro i j hij
  unfold cut
  split_ifs with hi hc hj hjc
  all_goals try omega
  all_goals try norm_num
  all_goals try exact (GaussianCDF.cdf_positive _).le
  all_goals try exact (GaussianCDF.cdf_lt_one _).le
  exact GaussianCDF.cdf_strictMono.monotone
    (by exact_mod_cast Numeric.IEEESigned.midpoint_monotone hij)

noncomputable def partition : Partition cells where
  positive := Numeric.IEEESigned.cells_positive
  cut := cut
  monotone := cut_monotone
  first := by simp [cut]
  last := by
    have hn : cells ≠ 0 := Nat.ne_of_gt Numeric.IEEESigned.cells_positive
    simp only [cut,hn,↓reduceIte,le_refl]

def bounds (i : Nat) : RawBounds :=
  if i=0 then ⟨0,0⟩ else if cells ≤ i then ⟨1,1⟩
  else GaussianEnclosure.fastBounds (Numeric.IEEESigned.midpoint i)

theorem bounds_sound (i : Nat) :
    ((bounds i).lower : ℝ) ≤ partition.cut i ∧ partition.cut i ≤ ((bounds i).upper : ℝ) := by
  dsimp only [partition]
  unfold bounds cut
  split_ifs <;> try norm_num
  exact GaussianEnclosure.fastBounds_sound _

theorem bounds_zero : (bounds 0).upper = 0 := by simp [bounds]
theorem bounds_last : (bounds cells).lower = 1 := by
  have hn : cells ≠ 0 := Nat.ne_of_gt Numeric.IEEESigned.cells_positive
  simp only [bounds,hn,↓reduceIte,le_refl]

theorem bounds_central_width (i : Nat) (hi : i < cells)
    (hl : GaussianEnclosure.tailBudget < (bounds i).upper)
    (hu : (bounds i).lower < 1-GaussianEnclosure.tailBudget) :
    (bounds i).upper-(bounds i).lower ≤ GaussianEnclosure.cdfBudget := by
  by_cases hz : i = 0
  · subst i
    rw [bounds_zero] at hl
    have ht : (0 : ℚ) ≤ GaussianEnclosure.tailBudget := by
      change (0 : ℚ) ≤ 1 / (2 : ℚ)^140
      positivity
    exact False.elim ((not_lt_of_ge ht) hl)
  · have hc : ¬ cells ≤ i := not_le.mpr hi
    simp only [bounds,hz,hc,↓reduceIte] at hl hu ⊢
    exact GaussianEnclosure.fastBounds_central_width (Numeric.IEEESigned.midpoint i) hl hu

def ticketOutput (ticket : Fin (2^256)) : Option (Fin cells) :=
  gatedOutput cells 64 Numeric.IEEESigned.cells_positive bounds GaussianEnclosure.tailBudget ticket

def wordsOutput (source : EntropyVector.Words 4) : Option (Fin cells) :=
  ticketOutput (EntropyBits.ticket 256 (by decide) source)

def program : Program (Option (Fin cells)) := (EntropyVector.seedProgram 4).map wordsOutput

theorem program_law : program.law =
    (gatedImplementation cells 64 Numeric.IEEESigned.cells_positive (2^256) (by positivity)
      bounds GaussianEnclosure.tailBudget).law := by
  rw [program,Program.law_map]
  change (EntropyVector.seedProgram 4).law.map
    (ticketOutput ∘ EntropyBits.ticket 256 (by decide)) = _
  rw [← PMF.map_comp,EntropyBits.ticket_law,gatedImplementation,Program.law_map]
  with_unfolding_all rfl

noncomputable def ideal : ℝ → Fin cells := partition.ideal 64 ∘ GaussianCDF.cdf

@[fun_prop] theorem measurable_ideal : Measurable ideal :=
  (partition.measurable_ideal 64).comp GaussianCDF.cdf_measurable

theorem ideal_law : (gaussianReal 0 (1 : ℝ≥0)).map ideal =
    Probability.uniformUnit.measure.map (partition.ideal 64) := by
  rw [ideal,← Measure.map_map (partition.measurable_ideal 64) GaussianCDF.cdf_measurable,
    GaussianCDF.uniform_law]

theorem accepted_law_dominated (s : Set (Fin cells)) :
    program.law.toMeasure (PartialRoundLaw.accepted s) ≤
      (gaussianReal 0 (1 : ℝ≥0)) (ideal ⁻¹' s) := by
  rw [program_law]
  have h := gated_accepted_dominated partition 64 Numeric.IEEESigned.enough_search
    (2^256) (by positivity) bounds bounds_sound GaussianEnclosure.tailBudget s
  have hi := congrArg (fun measure : Measure (Fin cells) => measure s) ideal_law
  rw [Measure.map_apply measurable_ideal (MeasurableSet.of_discrete),
    Measure.map_apply (partition.measurable_ideal 64) (MeasurableSet.of_discrete)] at hi
  exact h.trans_eq hi.symm

theorem failure_bound : program.law.toMeasure {none} ≤
    2*ENNReal.ofReal ((GaussianEnclosure.tailBudget : ℝ)+(2^256 : ℝ)⁻¹)+
      cells*ENNReal.ofReal ((GaussianEnclosure.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹) := by
  rw [program_law]
  have h := gatedImplementation_failure_bound cells 64 Numeric.IEEESigned.cells_positive
    Numeric.IEEESigned.enough_search (2^256) (by positivity) bounds bounds_zero bounds_last
    GaussianEnclosure.tailBudget GaussianEnclosure.cdfBudget bounds_central_width
  with_unfolding_all simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end Stochastic.GaussianQuantile
