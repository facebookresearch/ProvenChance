-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Expectation
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-! Exact absolute tail bounds for finite branching programs from any even
moment. The proof uses the complete output law and permits zero moment
order and degenerate observables. -/

namespace Stochastic.FiniteMomentTail

open MeasureTheory

theorem absolute_probability {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    (p : Program Ω) (X : Ω → ℝ) (hX : Measurable X) (m : Nat) (t : ℝ) (ht : 0 < t) :
    p.law.toMeasure.real {value | t ≤ |X value|} ≤
      p.expect (fun value => X value^(2*m))/t^(2*m) := by
  classical
  let bad : Ω → ℝ := fun value => if t ≤ |X value| then 1 else 0
  have he : p.expect bad = p.law.toMeasure.real {value | t ≤ |X value|} := by
    have hf : bad = {value | t ≤ |X value|}.indicator (fun _ => (1 : ℝ)) := by
      funext value
      rw [Set.indicator_apply]
      rfl
    rw [Program.expect_eq_integral,hf,integral_indicator_const (1 : ℝ)
      (measurableSet_le measurable_const hX.abs)]
    simp only [smul_eq_mul,mul_one]
  have hpoint (value : Ω) : t^(2*m)*bad value ≤ X value^(2*m) := by
    dsimp only [bad]
    split_ifs with h
    · simpa only [mul_one,pow_mul,sq_abs] using pow_le_pow_left₀ ht.le h (2*m)
    · rw [mul_zero,pow_mul]
      exact pow_nonneg (sq_nonneg _) _
  have h := p.expect_mono hpoint
  rw [Program.expect_mul,he] at h
  exact (le_div_iff₀ (pow_pos ht _)).mpr (by simpa only [mul_comm] using h)

end Stochastic.FiniteMomentTail
