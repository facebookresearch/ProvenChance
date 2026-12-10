-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEESigned.Interior
public import Stochastic.Sampling.GatedCDFLaw
public import Stochastic.Randomness.EntropyBits
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.BoundedIEEESampler
open MeasureTheory ProbabilityTheory PartialCDFSearch
open scoped ENNReal NNReal

abbrev cells := Numeric.IEEESigned.cells

/-- Executable rational oracles and their finite-work error budget. No real
CDF or measure is stored in this runtime configuration. -/
structure Config where
  bounds : Nat → RawBounds
  tailBudget : ℚ
  cdfBudget : ℚ
  tail_nonnegative : 0 ≤ tailBudget
  cdf_nonnegative : 0 ≤ cdfBudget
  zero_upper : (bounds 0).upper = 0
  last_lower : (bounds cells).lower = 1
  central_width : ∀ j, j < cells → tailBudget < (bounds j).upper →
    (bounds j).lower < 1-tailBudget → (bounds j).upper-(bounds j).lower ≤ cdfBudget
  budget : (2 : ℚ)*(tailBudget+1/2^256)+2^64*(cdfBudget+2/2^256) ≤ 1/2^128

def ticketOutput (cfg : Config) (ticket : Fin (2^256)) : Option (Fin cells) :=
  gatedOutput cells 64 Numeric.IEEESigned.cells_positive cfg.bounds cfg.tailBudget ticket

def wordsOutput (cfg : Config) (source : EntropyVector.Words 4) : Option (Fin cells) :=
  ticketOutput cfg (EntropyBits.ticket 256 (by decide) source)

def program (cfg : Config) : Program (Option (Fin cells)) :=
  (EntropyVector.seedProgram 4).map (wordsOutput cfg)

theorem program_law (cfg : Config) : (program cfg).law =
    (gatedImplementation cells 64 Numeric.IEEESigned.cells_positive (2^256) (by positivity)
      cfg.bounds cfg.tailBudget).law := by
  rw [program,Program.law_map]
  change (EntropyVector.seedProgram 4).law.map
    (ticketOutput cfg ∘ EntropyBits.ticket 256 (by decide)) = _
  rw [← PMF.map_comp,EntropyBits.ticket_law,gatedImplementation,Program.law_map]
  with_unfolding_all rfl

theorem cells_le_two_pow64 : cells ≤ 2^64 := by with_unfolding_all decide

theorem real_budget (cfg : Config) :
    (2 : ℝ)*((cfg.tailBudget : ℝ)+(2^256 : ℝ)⁻¹)+
      2^64*((cfg.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹) ≤ 1/2^128 := by
  have h := Rat.cast_le (K := ℝ).mpr cfg.budget
  push_cast at h
  with_unfolding_all simpa only [one_div,div_eq_mul_inv,one_mul] using h

theorem failure_bound (cfg : Config) : (program cfg).law.toMeasure {none} ≤
    2*ENNReal.ofReal ((cfg.tailBudget : ℝ)+(2^256 : ℝ)⁻¹)+
      cells*ENNReal.ofReal ((cfg.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹) := by
  rw [program_law]
  have h := gatedImplementation_failure_bound cells 64 Numeric.IEEESigned.cells_positive
    Numeric.IEEESigned.enough_search (2^256) (by positivity) cfg.bounds cfg.zero_upper cfg.last_lower
    cfg.tailBudget cfg.cdfBudget cfg.central_width
  with_unfolding_all simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem failure_two_pow128 (cfg : Config) :
    (program cfg).law.toMeasure {none} ≤ ENNReal.ofReal (1/2^128) := by
  have ht : (0 : ℝ) ≤ (cfg.tailBudget : ℝ) := Rat.cast_nonneg.mpr cfg.tail_nonnegative
  have he : (0 : ℝ) ≤ (cfg.cdfBudget : ℝ) := Rat.cast_nonneg.mpr cfg.cdf_nonnegative
  have ha : 0 ≤ (cfg.tailBudget : ℝ)+(2^256 : ℝ)⁻¹ := by positivity
  have hb : 0 ≤ (cfg.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹ := by positivity
  have hc : (cells : ℝ≥0∞) ≤ (2^64 : ℝ≥0∞) := by exact_mod_cast cells_le_two_pow64
  calc
    (program cfg).law.toMeasure {none} ≤ _ := failure_bound cfg
    _ ≤ 2*ENNReal.ofReal ((cfg.tailBudget : ℝ)+(2^256 : ℝ)⁻¹)+
        (2^64 : ℝ≥0∞)*ENNReal.ofReal ((cfg.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hc zero_le)
    _ = ENNReal.ofReal ((2 : ℝ)*((cfg.tailBudget : ℝ)+(2^256 : ℝ)⁻¹)+
        2^64*((cfg.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹)) := by
      symm
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2^64)]
      norm_num
    _ ≤ ENNReal.ofReal (1/2^128) := ENNReal.ofReal_le_ofReal (real_budget cfg)

end Stochastic.BoundedIEEESampler
