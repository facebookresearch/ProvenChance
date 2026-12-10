-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.ProbabilityLimit
public import Stochastic.MCMC.CFTP.StationaryKernel
public import Stochastic.MCMC.CFTP.KernelExecution
@[expose] public section

namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

/-- The full unbounded CFTP outcome has the checked stationary law, including
zero mass for divergence. This is an equality of measures on every event. -/
theorem outcome_stationary_law {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L)) (initial : PMF (Fin N))
    (stationary : Stationary (choices.map images) initial)
    (coalescence : noncoalescence positive (choices.map images) < 1) :
    (ChoiceStream.measure choices).map (outcome positive images) = (initial.map some).toMeasure := by
  apply Measure.ext_of_singleton
  intro value
  rw [Measure.map_apply (measurable_outcome positive images) (measurableSet_singleton value),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton value)]
  cases value with
  | none =>
    change (ChoiceStream.measure choices) {source | outcome positive images source = none} = (initial.map some) none
    rw [outcome_almost_sure_termination positive images choices coalescence]
    simp [PMF.map_apply]
  | some output =>
    change (ChoiceStream.measure choices) {source | outcome positive images source = some output} = (initial.map some) (some output)
    rw [outcome_some_measure positive images choices initial stationary coalescence output]
    simp [PMF.map_apply,Option.some.injEq,tsum_fintype]

/-- Exact rational stationarity and a strict rational noncoalescence bound
suffice. The certificate verifies the actual kernel rather than asserting
anything about its CFTP output. -/
theorem Kernel.outcome_stationary_law {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (positive : 0 < N)
    (stationary : StationaryCertificate kernel initial)
    (coalescence : kernel.failureMass positive < 1) :
    (ChoiceStream.measure kernel.choices.pmf).map (outcome positive kernel.image) =
      (initial.pmf.map some).toMeasure := by
  apply Stochastic.CFTP.outcome_stationary_law positive kernel.image kernel.choices.pmf initial.pmf stationary.sound
  rw [← Kernel.mapPMF,kernel.noncoalescence_exact]
  have h : (kernel.failureMass positive : ℝ) < 1 := by exact_mod_cast coalescence
  exact ENNReal.ofReal_lt_one.mpr h

end Stochastic.CFTP
