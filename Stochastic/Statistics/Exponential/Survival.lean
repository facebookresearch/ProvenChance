-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
@[expose] public section
namespace Stochastic.ExponentialRace
open MeasureTheory ProbabilityTheory Set

/-- The survival function used in the exponential-race proof is derived
from the actual continuous distribution, including negative thresholds. -/
theorem survival (rate : ℝ) (positive : 0<rate) (threshold : ℝ) :
    (expMeasure rate).real (Ioi threshold)=
      if 0≤threshold then Real.exp (-(rate*threshold)) else 1 := by
  let := isProbabilityMeasure_expMeasure positive
  have h := cdf_expMeasure_eq positive threshold
  rw [cdf_eq_real] at h
  have complement : Ioi threshold=(Iic threshold)ᶜ := by ext x; simp
  rw [complement,measureReal_compl measurableSet_Iic,probReal_univ,h]
  split_ifs <;> ring

/-- Every singleton of an exponential clock has zero measure, so open and closed race
thresholds have the same mass. No tie-probability assumption is supplied. -/
theorem no_atoms (rate : ℝ) : NullSingletonClass (expMeasure rate) := by
  unfold expMeasure gammaMeasure
  infer_instance

theorem survival_closed (rate : ℝ) (positive : 0<rate) (threshold : ℝ) :
    (expMeasure rate).real (Ici threshold)=
      if 0≤threshold then Real.exp (-(rate*threshold)) else 1 := by
  let := no_atoms rate
  rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := expMeasure rate) (a := threshold))]
  exact survival rate positive threshold

end Stochastic.ExponentialRace
