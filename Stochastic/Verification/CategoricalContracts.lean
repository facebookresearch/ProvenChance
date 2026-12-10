-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.CLI.Categorical

@[expose] public section
namespace Stochastic.CLI.Categorical
open CategoricalDigits
open scoped BigOperators ENNReal

/-- The reported finite-budget atom is the unconditional mass of the
cached bit program, including its explicit exhausted outcome. -/
theorem boundedAtom_correct {M : Nat} (data : Weights M) (fuel : Nat) (i : Fin M) :
    ((BitProgram.program (data.cachedSampler fuel)).law (some i)).toReal =
      (boundedAtom data fuel i : ℝ) := by
  rw [data.cachedSampler_correct]
  by_cases h : ∀ j, data.weights j < data.denominator
  · simp only [Weights.sampler,boundedAtom,dite_eq_left h,ite_eq_left h]
    rw [(data.table h).accepted_mass]
    simp only [Table.quotient,Weights.table,Rat.cast_div,Rat.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]
    push_cast
    rfl
  · simp only [Weights.sampler,boundedAtom,dite_eq_right h,ite_eq_right h]
    have hp := data.pure_probability (data.pureIndex h) (data.pureIndex_weight h) i
    unfold Weights.probability at hp
    have he : (probability data i : ℝ) = if i=data.pureIndex h then 1 else 0 := by
      simpa only [probability,Rat.cast_div,Rat.cast_natCast] using hp
    rw [he]
    simp only [BitProgram.program,BitProgram.evaluation,Program.map_pure,
      Program.law_pure,PMF.pure_apply]
    split_ifs <;> simp_all

/-- The reported failure mass equals the actual exhausted atom. -/
theorem exactFailure_correct {M : Nat} (data : Weights M) (fuel : Nat) :
    ((BitProgram.program (data.cachedSampler fuel)).law none).toReal =
      (exactFailure data fuel : ℝ) := by
  rw [data.cachedSampler_correct]
  by_cases h : ∀ j, data.weights j < data.denominator
  · simp only [Weights.sampler,exactFailure,dite_eq_left h,ite_eq_left h]
    rw [(data.table h).failure_mass]
    simp only [Table.active,Table.quotient,Weights.table,Rat.cast_div,
      Rat.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]
    push_cast
    rfl
  · simp only [Weights.sampler,exactFailure,dite_eq_right h,ite_eq_right h]
    simp only [BitProgram.program,BitProgram.evaluation,Program.map_pure,
      Program.law_pure,PMF.pure_apply,Rat.cast_zero]
    rw [ite_eq_right (by intro he; cases he),ENNReal.toReal_zero]

/-- Clipping the proved failure bound at one preserves its validity. -/
theorem failureBound_correct {M : Nat} (data : Weights M) (fuel : Nat) :
    ((BitProgram.program (data.cachedSampler fuel)).law none).toReal ≤
      (failureBound data fuel : ℝ) := by
  by_cases h : ∀ j, data.weights j < data.denominator
  · rw [data.cachedSampler_correct]
    simp only [Weights.sampler,dite_eq_left h,failureBound,ite_eq_left h,
      Rat.cast_min,Rat.cast_one,Rat.cast_div,Rat.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]
    apply le_min
    · have hp := ((BitProgram.program ((data.table h).sampler fuel)).law).coe_le_one none
      have hr := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hp
      simpa only [ENNReal.toReal_one] using hr
    · push_cast
      exact (data.table h).failure_bound fuel
  · rw [exactFailure_correct]
    simp only [exactFailure,failureBound,ite_eq_right h,Rat.cast_zero,le_refl]

/-- Report normalization uses the exact stored binary64 values, with an
exact real total rather than a rounded native Float sum. -/
theorem probability_correct {M : Nat} {raw : Vector Float M}
    (data : FloatWeights raw) (i : Fin M) :
    (probability data.rational.cachedNormalized i : ℝ) =
      Numeric.IEEE.real raw[i.val]/(∑ j : Fin M, Numeric.IEEE.real raw[j.val]) := by
  rw [data.rational.cachedNormalized_correct]
  simpa only [probability,Weights.probability,Rat.cast_div,Rat.cast_natCast]
    using data.normalized_probability i

/-- The same eagerly prepared weights used by the CLI have the exact
unbounded native-transition law under the proved fair-bit source model. -/
theorem cached_native_law {M : Nat} {raw : Vector Float M}
    (data : FloatWeights raw) (i : Fin M) :
    FairBitStream.measure {bits | (data.rational.cachedNormalized.streamExecution bits).map
      (fun result => result.1.1)=some i} =
      ENNReal.ofReal (Numeric.IEEE.real raw[i.val]/(∑ j : Fin M, Numeric.IEEE.real raw[j.val])) := by
  rw [data.rational.cachedNormalized_correct]
  exact data.native_law i

end Stochastic.CLI.Categorical
