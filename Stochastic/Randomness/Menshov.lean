-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.Menshov
public import Stochastic.Randomness.Pairwise
public import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace Stochastic.PairwiseGenerator

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {p : Nat} [Fact p.Prime]

/-- Center the actual affine observations and pad with zeros beyond the field
horizon. The padding allows a dyadic envelope even when `p` is not a power of two. -/
noncomputable def centeredObservation (data : Fin p → ℝ) (i : Nat)
    (seed : Fin p × Fin p) : ℝ :=
  if h : i < p then data (index seed ⟨i, h⟩) - populationMean data else 0

theorem centered_expectation (data : Fin p → ℝ) (i : Nat) :
    (∫ seed, centeredObservation data i seed ∂seedLaw) = 0 := by
  by_cases hi : i < p
  · simp only [centeredObservation, hi, ↓reduceDIte]
    rw [integral_sub (by stoch_integrability) (integrable_const _),
      observation_expectation, integral_const]
    simp
  · simp [centeredObservation, hi]

theorem centered_orthogonal (data : Fin p → ℝ) :
    RademacherMenshov.Orthogonal (centeredObservation data) (seedLaw (p := p)) := by
  constructor
  · intro i
    stoch_integrability
  · intro i j hij
    by_cases hi : i < p
    · by_cases hj : j < p
      · have hfin : (⟨i, hi⟩ : Fin p) ≠ ⟨j, hj⟩ := by
          intro h
          exact hij (congrArg Fin.val h)
        have hind : IndepFun (centeredObservation data i) (centeredObservation data j) seedLaw := by
          change IndepFun (fun seed => centeredObservation data i seed)
            (fun seed => centeredObservation data j seed) seedLaw
          simpa only [centeredObservation, hi, hj, ↓reduceDIte, Function.comp_def] using
            (independent _ _ hfin).comp
              (Measurable.of_discrete (f := fun k => data k - populationMean data))
              (Measurable.of_discrete (f := fun k => data k - populationMean data))
        rw [hind.integral_fun_mul_eq_mul_integral (by stoch_measurability)
          (by stoch_measurability), centered_expectation, centered_expectation, zero_mul]
      · simp [centeredObservation, hj]
    · simp [centeredObservation, hi]

theorem centered_second_moment (data : Fin p → ℝ) (i : Nat) (hi : i < p) :
    (∫ seed, (centeredObservation data i seed)^2 ∂seedLaw) = populationVariance data := by
  have hv := observation_variance data ⟨i, hi⟩
  rw [ProbabilityTheory.variance_eq_integral (by stoch_measurability), observation_expectation] at hv
  simpa only [centeredObservation, hi, ↓reduceDIte] using hv

theorem centered_second_moment_le (data : Fin p → ℝ) (i : Nat) :
    (∫ seed, (centeredObservation data i seed)^2 ∂seedLaw) ≤ populationVariance data := by
  by_cases hi : i < p
  · exact (centered_second_moment data i hi).le
  · simpa [centeredObservation, hi] using populationVariance_nonneg (Nat.Prime.pos Fact.out) data

/-- A finite-horizon bound through `2^depth` under the exact affine field-seed law. No IID stream
or martingale premise is substituted for the executed counter family. -/
theorem maximal_tail (data : Fin p → ℝ) (depth : Nat) (t : ℝ) (ht : 0 < t) :
    seedLaw.real {seed | ∃ k : Nat, k ≤ 2^depth ∧
      t ≤ |RademacherMenshov.blockSum (fun i => centeredObservation data i seed) 0 k|} ≤
      ((depth : ℝ)+1)^2 * (2^depth : Nat) * populationVariance data / t^2 := by
  have hs : RademacherMenshov.blockSum
      (fun i => ∫ seed, (centeredObservation data i seed)^2 ∂seedLaw) 0 (2^depth) ≤
      (2^depth : Nat) * populationVariance data := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (2^depth), populationVariance data :=
        Finset.sum_le_sum (fun i _ => centered_second_moment_le data (0+i))
      _ = _ := by simp
  apply (RademacherMenshov.maximal_tail (centered_orthogonal data) depth t ht).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (sq_nonneg ((depth : ℝ)+1))

end Stochastic.PairwiseGenerator
