-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Certificate
public import Mathlib.Data.Finset.Max
@[expose] public section

namespace Stochastic.GaussianSmoothing
open MeasureTheory Set
open scoped ENNReal

noncomputable def prediction {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) : Fin classes :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun label : Fin classes => (law center sigma classifier).real {label})
    ⟨classifier (fun _ => 0),Finset.mem_univ _⟩)

theorem prediction_max {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) :
    (law center sigma classifier).real {label}≤(law center sigma classifier).real {prediction center sigma classifier} :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun label : Fin classes => (law center sigma classifier).real {label})
    ⟨classifier (fun _ => 0),Finset.mem_univ _⟩)).2 label (Finset.mem_univ label)

/-- A strict majority fixes the smoothed prediction for every number of
classes and every tie policy for the remaining classes. -/
theorem majority_prediction {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (majority : 1/2<(law center sigma classifier).real {label}) : prediction center sigma classifier=label := by
  by_contra different
  have subset : ({prediction center sigma classifier} : Set (Fin classes))⊆{label}ᶜ := by
    intro result equal
    simp only [mem_singleton_iff] at equal
    subst result
    exact different
  have other := measureReal_mono (μ := law center sigma classifier) subset
  rw [measureReal_compl (measurableSet_singleton label),probReal_univ] at other
  have maximal := prediction_max center sigma classifier label
  linarith

end Stochastic.GaussianSmoothing
