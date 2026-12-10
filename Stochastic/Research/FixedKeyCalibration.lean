-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Law
@[expose] public section
namespace Stochastic.FixedKeyCalibration
open scoped ENNReal

/-- A calibrated finite p-value can be significant for one entire key fiber.
Repeating documents under that fixed key cannot create fresh key randomness. -/
def pvalue (key : Fin 2) : ℚ := if key.val=0 then 1/2 else 1

theorem key_zero : pvalue 0=1/2 := rfl

theorem exact_alarm_probability :
    (uniformLaw 2 (by decide)).toOuterMeasure {key | pvalue key≤1/2}=(2 : ENNReal)⁻¹ := by
  rw [PMF.toOuterMeasure_apply,tsum_fintype]
  simp only [Set.indicator_apply,uniformLaw_apply]
  norm_num [Fin.sum_univ_two,pvalue]

/-- Calibration over the key law does not imply the corresponding bound
for every fixed key: at key zero every document in this family is significant. -/
def documentPValue {D : Nat} (_document : Fin D) (key : Fin 2) : ℚ := pvalue key

theorem every_document_significant {D : Nat} (d : Fin D) : documentPValue d 0≤1/2 := by
  exact le_rfl

theorem fixed_key_strictly_exceeds :
    (1 : ℚ)>1/2 ∧ pvalue 0≤1/2 := by
  constructor
  · norm_num
  · rw [key_zero]

end Stochastic.FixedKeyCalibration
