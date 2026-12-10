-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.CDFTransport.Product
public import Mathlib.MeasureTheory.Constructions.Pi
@[expose] public section
namespace Stochastic.ProductOrderTransport
open Set MeasureTheory
open scoped BigOperators

/-- Fubini for the complete product, preserving the actual coordinate order. -/
theorem pi_cons_real {n : Nat} (measures : Fin (n+1) → Measure ℝ)
    [∀ i,IsProbabilityMeasure (measures i)] (event : Set (Fin (n+1) → ℝ))
    (measurable : MeasurableSet event) :
    (Measure.pi measures).real event=
      ((measures 0).prod (Measure.pi (fun i : Fin n => measures i.succ))).real
        ((fun pair : ℝ × (Fin n → ℝ) => Fin.cons pair.1 pair.2) ⁻¹' event) := by
  have h := ((measurePreserving_piFinSuccAbove measures 0).symm).map_eq
  have function : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm :
      ℝ × (Fin n → ℝ) → (Fin (n+1) → ℝ))=
      (fun pair => Fin.cons pair.1 pair.2) := by
    funext pair
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
    rfl
  simp only [Fin.zero_succAbove] at h
  rw [function] at h
  rw [← h]
  exact map_measureReal_apply (by fun_prop) measurable

end Stochastic.ProductOrderTransport
