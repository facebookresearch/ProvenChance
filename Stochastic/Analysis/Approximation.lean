-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Mean
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Transferring a guarantee through a supplied numerical-error bound

This module exposes the numerical-error assumption needed for an approximate
backend. It does not assert that IEEE arithmetic satisfies a particular bound.
-/

namespace Stochastic

open MeasureTheory

/-- A uniform approximation error shifts a deviation threshold by that error. -/
theorem deviation_event_subset {Ω : Type*} (exact approx : Ω → ℝ) (center ε η : ℝ)
    (herror : ∀ ω, |approx ω - exact ω| ≤ η) :
    {ω | ε + η ≤ |approx ω - center|} ⊆ {ω | ε ≤ |exact ω - center|} := by
  intro ω hω
  change ε + η ≤ |approx ω - center| at hω
  change ε ≤ |exact ω - center|
  have htriangle := abs_sub_le (approx ω) (exact ω) center
  linarith [herror ω]

/-- Any approximate post-processing of the same sample vector inherits the
mean estimator's bound when a uniform numerical-error bound is supplied. -/
theorem sampleMean_approx_chebyshev (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℝ) (approx : (Fin n → Fin m) → ℝ) (ε η : ℝ) (hε : 0 < ε)
    (herror : ∀ indices, |approx indices - average data indices| ≤ η) :
    ((Program.iid n (Program.uniform m hm)).map approx).law.toMeasure
        {x | ε + η ≤ |x - populationMean data|} ≤
      ENNReal.ofReal (populationVariance data / ((n : ℝ) * ε ^ 2)) := by
  rw [Program.law_map,
    ← PMF.toMeasure_map approx (Program.iid n (Program.uniform m hm)).law
      (by stoch_measurability), Program.law_iid_toMeasure, Program.law_uniform,
    Measure.map_apply (by stoch_measurability) (by stoch_measurability), Set.preimage_ofPred_eq]
  have h := sampleMean_chebyshev n hn m hm data ε hε
  rw [sampleMean_real_law,
    Measure.map_apply (by stoch_measurability) (by stoch_measurability), Set.preimage_ofPred_eq] at h
  exact (measure_mono (deviation_event_subset (average data) approx (populationMean data) ε η herror)).trans h

end Stochastic
