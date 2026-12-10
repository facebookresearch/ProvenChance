-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalWeights
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Ring.Rat

@[expose] public section
namespace Stochastic.CategoricalDigits
open scoped BigOperators

/-- Exact nonnegative rational weights with positive total mass. -/
structure RationalWeights (M : Nat) where
  values : Vector ℚ M
  nonnegative : ∀ i : Fin M, 0 ≤ values[i.val]
  positive : 0 < ∑ i : Fin M, values[i.val]

def RationalWeights.commonDenominator {M : Nat} (data : RationalWeights M) : Nat :=
  Finset.univ.lcm (fun i : Fin M => data.values[i.val].den)

theorem RationalWeights.common_positive {M : Nat} (data : RationalWeights M) :
    0 < data.commonDenominator := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i _ => data.values[i.val].den_nz)

theorem RationalWeights.den_dvd {M : Nat} (data : RationalWeights M) (i : Fin M) :
    data.values[i.val].den ∣ data.commonDenominator := Finset.dvd_lcm (Finset.mem_univ i)

def RationalWeights.integerWeight {M : Nat} (data : RationalWeights M) (i : Fin M) : Nat :=
  data.values[i.val].num.toNat*(data.commonDenominator/data.values[i.val].den)

theorem RationalWeights.integerWeight_cast {M : Nat} (data : RationalWeights M) (i : Fin M) :
    (data.integerWeight i : ℚ) = data.values[i.val]*(data.commonDenominator:ℚ) := by
  have hnum : (data.values[i.val].num.toNat:ℤ) = data.values[i.val].num :=
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr (data.nonnegative i))
  have hc : (data.values[i.val].num.toNat:ℚ) = (data.values[i.val].num:ℚ) := by
    exact_mod_cast hnum
  have hd : data.commonDenominator/data.values[i.val].den*data.values[i.val].den =
      data.commonDenominator := Nat.div_mul_cancel (data.den_dvd i)
  have hdc : ((data.commonDenominator/data.values[i.val].den:Nat):ℚ)*
      (data.values[i.val].den:ℚ) = (data.commonDenominator:ℚ) := by exact_mod_cast hd
  unfold RationalWeights.integerWeight
  push_cast
  rw [hc]
  have hn : (data.values[i.val].den:ℚ) ≠ 0 := by exact_mod_cast data.values[i.val].den_nz
  calc
    _ = ((data.values[i.val].num:ℚ)/(data.values[i.val].den:ℚ))*
        ((data.commonDenominator/data.values[i.val].den:Nat):ℚ)*(data.values[i.val].den:ℚ) := by
          field_simp
    _ = data.values[i.val]*(data.commonDenominator:ℚ) := by
      rw [Rat.num_div_den]
      rw [mul_assoc,hdc]

def RationalWeights.integerTotal {M : Nat} (data : RationalWeights M) : Nat := ∑ i, data.integerWeight i

theorem RationalWeights.integerTotal_cast {M : Nat} (data : RationalWeights M) :
    (data.integerTotal:ℚ) = (∑ i : Fin M, data.values[i.val])*(data.commonDenominator:ℚ) := by
  unfold RationalWeights.integerTotal
  push_cast
  simp_rw [data.integerWeight_cast]
  rw [Finset.sum_mul]

theorem RationalWeights.integerTotal_positive {M : Nat} (data : RationalWeights M) :
    0 < data.integerTotal := by
  have hD : (0:ℚ) < data.commonDenominator := by exact_mod_cast data.common_positive
  have h := mul_pos data.positive hD
  rw [← data.integerTotal_cast] at h
  exact_mod_cast h

def RationalWeights.normalized {M : Nat} (data : RationalWeights M) : Weights M where
  weights := data.integerWeight
  denominator := data.integerTotal
  positive := data.integerTotal_positive
  normalized := rfl

theorem RationalWeights.normalized_probability {M : Nat} (data : RationalWeights M) (i : Fin M) :
    (data.normalized.weights i:ℚ)/(data.normalized.denominator:ℚ) =
      data.values[i.val]/(∑ j : Fin M, data.values[j.val]) := by
  change (data.integerWeight i:ℚ)/(data.integerTotal:ℚ) = _
  rw [data.integerWeight_cast,data.integerTotal_cast]
  have hD : (data.commonDenominator:ℚ) ≠ 0 := by exact_mod_cast data.common_positive.ne'
  exact mul_div_mul_right _ _ hD

/-- Validate before constructing a sampler. No normalization uses Float arithmetic. -/
def RationalWeights.prepare {M : Nat} (values : Vector ℚ M) : Option (RationalWeights M) :=
  if hn : ∀ i : Fin M, 0 ≤ values[i.val] then
    if hp : 0 < ∑ i : Fin M, values[i.val] then some ⟨values,hn,hp⟩ else none
  else none

theorem RationalWeights.prepare_complete {M : Nat} (values : Vector ℚ M)
    (hn : ∀ i : Fin M, 0 ≤ values[i.val]) (hp : 0 < ∑ i : Fin M, values[i.val]) :
    RationalWeights.prepare values = some ⟨values,hn,hp⟩ := by
  simp only [prepare,dite_eq_left hn,dite_eq_left hp]

end Stochastic.CategoricalDigits
