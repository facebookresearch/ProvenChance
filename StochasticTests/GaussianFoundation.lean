-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.AllBounds
public import Stochastic.Numeric.IEEEPositive.Rounding
@[expose] public section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
namespace Stochastic.GaussianFoundationFixture
open PartialCDFSearch

noncomputable def cut (i : Nat) : ℝ := if i=0 then 0 else if i=1 then 3/8 else 1

noncomputable def partition : Partition 2 where
  positive := by decide
  cut := cut
  monotone := by
    intro i j hij
    unfold cut
    split_ifs <;> norm_num at * <;> omega
  first := by norm_num [cut]
  last := by norm_num [cut]

def bounds (i : Nat) : RawBounds :=
  if i=0 then ⟨0,0⟩ else if i=1 then ⟨1/3,5/12⟩ else ⟨1,1⟩

theorem bounds_sound (i : Nat) :
    ((bounds i).lower : ℝ) ≤ partition.cut i ∧ partition.cut i ≤ ((bounds i).upper : ℝ) := by
  unfold bounds partition cut
  split_ifs <;> simp_all; norm_num

theorem accepted_left : output 2 1 (by decide) bounds (⟨4,by decide⟩ : Fin 16) = some 0 := by
  with_unfolding_all decide

theorem rejected_left_overlap : output 2 1 (by decide) bounds (⟨5,by decide⟩ : Fin 16) = none := by
  with_unfolding_all decide

theorem rejected_right_overlap : output 2 1 (by decide) bounds (⟨6,by decide⟩ : Fin 16) = none := by
  with_unfolding_all decide

theorem accepted_right : output 2 1 (by decide) bounds (⟨7,by decide⟩ : Fin 16) = some 1 := by
  with_unfolding_all decide

theorem normal_zero_bounds : GaussianEnclosure.allBounds 0 = ⟨1/2,1/2⟩ := by
  have hl : (GaussianEnclosure.allBounds 0).lower = 1/2 := by with_unfolding_all decide
  have hu : (GaussianEnclosure.allBounds 0).upper = 1/2 := by with_unfolding_all decide
  cases he : GaussianEnclosure.allBounds 0 with
  | mk lower upper =>
    simp only [he] at hl hu
    subst lower
    subst upper
    rfl

def sixteen : Numeric.IEEEPositive.Code := ⟨4625196817309499392,by decide⟩

theorem sixteen_value : Numeric.IEEEPositive.value sixteen = 16 := by
  with_unfolding_all decide

theorem sixteen_native : Numeric.IEEEPositive.native sixteen = Float.ofBits 4625196817309499392 := by
  exact Numeric.IEEEPositive.native_eq_ofBits sixteen

/-- A 256-bit ticket covers the entire finite binary64 code count at k=128. -/
theorem budget_checked :
    (2 : ℚ)*(GaussianEnclosure.tailBudget+1/2^256)+
      2^64*(GaussianEnclosure.cdfBudget+2/2^256) ≤ 1/2^128 := by
  with_unfolding_all decide

end Stochastic.GaussianFoundationFixture
