-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Mean
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Sample complexity and convergence in probability of the empirical mean -/

namespace Stochastic

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- A sample-count condition giving a prescribed upper bound on deviation
probability. The condition uses population variance and positive tolerances. -/
theorem sampleMean_sampleComplexity (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hsamples : populationVariance data / (δ * ε ^ 2) ≤ (n : ℝ)) :
    (sampleMean MeanOps.real n hn m hm data).law.toMeasure
        {x | ε ≤ |x - populationMean data|} ≤ ENNReal.ofReal δ := by
  have hvar : populationVariance data ≤ (n : ℝ) * (δ * ε ^ 2) :=
    (div_le_iff₀ (mul_pos hδ (sq_pos_of_pos hε))).mp hsamples
  have hbound : populationVariance data / ((n : ℝ) * ε ^ 2) ≤ δ := by
    apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos hε))).mpr
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hvar
  exact (sampleMean_chebyshev n hn m hm data ε hε).trans (ENNReal.ofReal_le_ofReal hbound)

/-- For every positive deviation threshold, the program's deviation probability
tends to zero as its sample count tends to infinity. Counts are `k + 1`, so every
program in the sequence has a positive denominator. -/
theorem sampleMean_consistent (m : Nat) (hm : 0 < m) (data : Fin m → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto
      (fun k : Nat => (sampleMean MeanOps.real (k + 1) (Nat.succ_pos k) m hm data).law.toMeasure
        {x | ε ≤ |x - populationMean data|}) atTop (𝓝 0) := by
  have hreal : Tendsto
      (fun k : Nat => populationVariance data / (((k + 1 : Nat) : ℝ) * ε ^ 2))
      atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (populationVariance data / ε ^ 2)).comp
      (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, div_div, mul_comm] using h
  have hupper : Tendsto
      (fun k : Nat => ENNReal.ofReal (populationVariance data / (((k + 1 : Nat) : ℝ) * ε ^ 2)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) (fun k => sampleMean_chebyshev (k + 1) (Nat.succ_pos k) m hm data ε hε)

end Stochastic
