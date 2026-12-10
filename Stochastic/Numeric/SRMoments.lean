-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.SRCell
public import Stochastic.Statistics.FiniteMomentTail

@[expose] public section

/-! Fixed-input FloatLib quantization by the complete polynomial key. Exact
finite-word drift is separated from the centered error; arbitrary weighted
even moments and absolute tails transfer through the actual k-wise words. -/

namespace Stochastic.SRMoments

open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open MeasureTheory
open scoped BigOperators

noncomputable def data {fmt : FloatFormat} (cell : SRCell.Cell fmt) (word : Fin BinaryGenerator.cardinal) : ℝ :=
  ((cell.value word-cell.input : ℚ) : ℝ)

noncomputable def error {fmt : FloatFormat} {W N : Nat}
    (cells : Fin N → SRCell.Cell fmt) (points : Fin N → Fin BinaryGenerator.cardinal)
    (weights : Fin N → ℝ) (source : EntropyVector.Words W) : ℝ :=
  ∑ i : Fin N, weights i*data (cells i) (BinaryGenerator.seededIndex source (points i))

noncomputable def drift {fmt : FloatFormat} {N : Nat}
    (cells : Fin N → SRCell.Cell fmt) (weights : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, weights i*((cells i).drift : ℝ)

noncomputable def driftBound {fmt : FloatFormat} {N : Nat}
    (cells : Fin N → SRCell.Cell fmt) (weights : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, |weights i| * ((cells i).gap : ℝ)/(BinaryGenerator.cardinal : ℝ)

theorem data_bound {fmt : FloatFormat} (cell : SRCell.Cell fmt) (word : Fin BinaryGenerator.cardinal) :
    |data cell word| ≤ (cell.gap : ℝ) := by
  unfold data
  exact_mod_cast cell.error_bound word

theorem error_measurable {fmt : FloatFormat} {W N : Nat}
    (cells : Fin N → SRCell.Cell fmt) (points : Fin N → Fin BinaryGenerator.cardinal)
    (weights : Fin N → ℝ) : Measurable (error (W := W) cells points weights) := by
  unfold error
  exact Finset.measurable_fun_sum Finset.univ (fun i _ =>
    ((Measurable.of_discrete (f := data (cells i))).comp
      (BinaryGenerator.measurable_seededIndex (points i))).const_mul (weights i))

theorem error_centered {fmt : FloatFormat} {W N : Nat}
    (cells : Fin N → SRCell.Cell fmt) (points : Fin N → Fin BinaryGenerator.cardinal)
    (weights : Fin N → ℝ) (source : EntropyVector.Words W) :
    error cells points weights source-drift cells weights =
      ∑ i : Fin N, weights i*BinaryMoments.observable points (fun i => data (cells i)) i source := by
  unfold error drift BinaryMoments.observable
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show BinaryMoments.wordProgram.expect (data (cells i)) = ((cells i).drift : ℝ) from
    (cells i).mean_error]
  ring

theorem drift_bound {fmt : FloatFormat} {N : Nat}
    (cells : Fin N → SRCell.Cell fmt) (weights : Fin N → ℝ) :
    |drift cells weights| ≤ driftBound cells weights := by
  unfold drift driftBound
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  calc
    _ ≤ |weights i| * ((cells i).gap : ℝ)/(BinaryGenerator.cardinal : ℝ) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (cells i).drift_bound (abs_nonneg _)
    _ = _ := rfl

theorem weighted_even_moment {fmt : FloatFormat} {W N m : Nat}
    (hm : 0 < m) (hmW : m ≤ W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (cells : Fin N → SRCell.Cell fmt) (points : Fin N → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (weights : Fin N → ℝ) :
    (EntropyVector.seedProgram W).expect
      (fun source => (error cells points weights source-drift cells weights)^(2*m)) ≤
        2*(6*(m : ℝ))^m*(∑ i : Fin N, weights i^2*((cells i).gap : ℝ)^2)^m := by
  have h := BinaryMoments.weighted_even_moment hm hmW hbudget points distinct
    (fun i => data (cells i)) (fun i => ((cells i).gap : ℝ))
    (fun i => Rat.cast_nonneg.mpr (abs_nonneg _)) (fun i word => data_bound (cells i) word) weights
  have he : (fun source : EntropyVector.Words W =>
      (error cells points weights source-drift cells weights)^(2*m)) =
      (fun source => (∑ i : Fin N, weights i*
        BinaryMoments.observable points (fun i => data (cells i)) i source)^(2*m)) := by
    funext source
    rw [error_centered]
  rw [he]
  exact h

theorem centered_tail {fmt : FloatFormat} {W N m : Nat}
    (hm : 0 < m) (hmW : m ≤ W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (cells : Fin N → SRCell.Cell fmt) (points : Fin N → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (weights : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | t ≤ |error cells points weights source-drift cells weights|} ≤
        2*(6*(m : ℝ))^m*(∑ i : Fin N, weights i^2*((cells i).gap : ℝ)^2)^m/t^(2*m) := by
  exact (FiniteMomentTail.absolute_probability _ _ ((error_measurable cells points weights).sub_const _) m t ht).trans
    (div_le_div_of_nonneg_right (weighted_even_moment hm hmW hbudget cells points distinct weights)
      (pow_nonneg ht.le _))

theorem biased_tail {fmt : FloatFormat} {W N m : Nat}
    (hm : 0 < m) (hmW : m ≤ W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (cells : Fin N → SRCell.Cell fmt) (points : Fin N → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (weights : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | t+driftBound cells weights ≤ |error cells points weights source|} ≤
        2*(6*(m : ℝ))^m*(∑ i : Fin N, weights i^2*((cells i).gap : ℝ)^2)^m/t^(2*m) := by
  have hsub : {source : EntropyVector.Words W | t+driftBound cells weights ≤ |error cells points weights source|} ⊆
      {source | t ≤ |error cells points weights source-drift cells weights|} := by
    intro source hs
    have h := abs_add_le (error cells points weights source-drift cells weights) (drift cells weights)
    rw [sub_add_cancel] at h
    have hd := drift_bound cells weights
    exact le_of_add_le_add_right (hs.trans (h.trans (add_le_add (le_refl _) hd)))
  exact (measureReal_mono hsub).trans (centered_tail hm hmW hbudget cells points distinct weights t ht)

end Stochastic.SRMoments
