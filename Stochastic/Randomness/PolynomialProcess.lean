-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.LimitedMaximal
public import Stochastic.Randomness.FiniteMean

@[expose] public section

/-! Finite polynomial counter streams with a constant continuation. Padding
does not spend extra counters or shorten the usable field horizon. Arbitrary
selected tail coordinates are completed to unused field points in the proof,
then ignored by constant observation maps. -/

namespace Stochastic.PolynomialGenerator

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {p : Nat}

/-- Complete the in-range coordinates of any distinct natural-index tuple
to distinct field points. Out-of-range coordinates are proof-only fillers. -/
theorem complete_counters {t : Nat} (sites : Fin t → Nat)
    (distinct : Function.Injective sites) (htp : t ≤ p) :
    ∃ points : Fin t → Fin p, Function.Injective points ∧
      ∀ i (hi : sites i < p), points i = ⟨sites i, hi⟩ := by
  classical
  let Inside := {i : Fin t // sites i < p}
  let Outside := {i : Fin t // ¬ sites i < p}
  let embedding : Inside ↪ Fin p :=
    ⟨fun i => ⟨sites i.val, i.property⟩,
      fun _ _ h => Subtype.ext (distinct (congrArg Fin.val h))⟩
  let Available := {x : Fin p // x ∉ Set.range embedding}
  have hrange : Fintype.card (Set.range embedding) = Fintype.card Inside :=
    Fintype.card_range embedding
  have havailable : Fintype.card Available = p - Fintype.card Inside := by
    change Fintype.card {x : Fin p // ¬x ∈ Set.range embedding} = _
    rw [Fintype.card_subtype_compl, hrange, Fintype.card_fin]
  have houtside : Fintype.card Outside = t - Fintype.card Inside := by
    change Fintype.card {i : Fin t // ¬sites i < p} = _
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
  obtain ⟨extra⟩ : Nonempty (Outside ↪ Available) :=
    Function.Embedding.nonempty_of_card_le (by rw [houtside, havailable]; omega)
  let points (i : Fin t) : Fin p :=
    if hi : sites i < p then embedding ⟨i, hi⟩ else (extra ⟨i, hi⟩).val
  refine ⟨points, ?_, ?_⟩
  · intro i j hij
    by_cases hi : sites i < p
    · by_cases hj : sites j < p
      · exact distinct (congrArg Fin.val (by simpa only [points, hi, hj, ↓reduceDIte] using hij))
      · have h : embedding ⟨i, hi⟩ = (extra ⟨j, hj⟩).val := by
          simpa only [points, hi, hj, ↓reduceDIte] using hij
        exact False.elim ((extra ⟨j, hj⟩).property ⟨⟨i, hi⟩, h⟩)
    · by_cases hj : sites j < p
      · have h : embedding ⟨j, hj⟩ = (extra ⟨i, hi⟩).val := by
          simpa only [points, hi, hj, ↓reduceDIte] using hij.symm
        exact False.elim ((extra ⟨i, hi⟩).property ⟨⟨j, hj⟩, h⟩)
      · have h : extra ⟨i, hi⟩ = extra ⟨j, hj⟩ := Subtype.ext (by
          simpa only [points, hi, hj, ↓reduceDIte] using hij)
        exact congrArg Subtype.val (extra.injective h)
  · intro i hi
    simp only [points, hi, ↓reduceDIte]
    rfl

variable [Fact p.Prime]

noncomputable def seedLaw (k : Nat) : Measure (Fin k → Fin p) :=
  (seedProgram (p := p) k).law.toMeasure

instance (k : Nat) : IsProbabilityMeasure (seedLaw (p := p) k) := by
  unfold seedLaw
  infer_instance

theorem index_measure {k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p) (point : Fin p) :
    (seedLaw (p := p) k).map (fun seed => index seed point) =
      (uniformLaw p (Nat.Prime.pos Fact.out)).toMeasure := by
  rw [seedLaw, PMF.toMeasure_map _ _ (Measurable.of_discrete), index_law hk hkp]

theorem observation_expectation {k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p)
    (data : Fin p → ℝ) (point : Fin p) :
    (∫ seed, data (index seed point) ∂seedLaw k) = populationMean data := by
  rw [← integral_map (f := data) (Measurable.of_discrete).aemeasurable
    (Measurable.of_discrete).stronglyMeasurable.aestronglyMeasurable, index_measure hk hkp]
  exact uniform_expectation (Nat.Prime.pos Fact.out) data

theorem observation_variance {k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p)
    (data : Fin p → ℝ) (point : Fin p) :
    variance (fun seed => data (index seed point)) (seedLaw k) = populationVariance data := by
  have h := variance_map (μ := seedLaw (p := p) k) (X := data) (Y := fun seed => index seed point)
    (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable
  rw [index_measure hk hkp, uniform_variance (Nat.Prime.pos Fact.out) data] at h
  simpa only [Function.comp_def] using h.symm

noncomputable def centeredObservation {k : Nat} (data : Fin p → ℝ) (i : Nat)
    (seed : Fin k → Fin p) : ℝ :=
  if hi : i < p then data (index seed ⟨i, hi⟩) - populationMean data else 0

theorem centered_limited_independent {k : Nat} (hkp : k ≤ p) (data : Fin p → ℝ) :
    LimitedIndependent k (centeredObservation (k := k) data) (seedLaw k) := by
  intro t sites distinct htk
  obtain ⟨points, hinj, hagree⟩ := complete_counters sites distinct (htk.trans hkp)
  have h := (independent_tuple points hinj htk hkp).comp
    (fun i (value : Fin p) => if sites i < p then data value - populationMean data else 0)
    (fun _ => Measurable.of_discrete)
  unfold seedLaw
  convert h using 1
  funext i seed
  by_cases hi : sites i < p
  · simp only [centeredObservation, hi, ↓reduceDIte, ↓reduceIte, Function.comp_def, hagree i hi]
  · simp only [centeredObservation, hi, ↓reduceDIte, ↓reduceIte, Function.comp_def]

theorem centered_expectation {k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p)
    (data : Fin p → ℝ) (i : Nat) :
    (∫ seed, centeredObservation (k := k) data i seed ∂seedLaw k) = 0 := by
  by_cases hi : i < p
  · simp only [centeredObservation, hi, ↓reduceDIte]
    rw [integral_sub (by stoch_integrability) (integrable_const _),
      observation_expectation hk hkp, integral_const]
    simp
  · simp [centeredObservation, hi]

theorem centered_four_wise (hp : 4 ≤ p) (data : Fin p → ℝ) :
    LimitedMaximal.CenteredFourWise (centeredObservation (k := 4) data) (seedLaw 4) where
  independent := centered_limited_independent hp data
  square_integrable := fun _ => by stoch_integrability
  centered := centered_expectation (by decide) hp data

theorem centered_second_moment {k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p)
    (data : Fin p → ℝ) (i : Nat) :
    (∫ seed, (centeredObservation (k := k) data i seed)^2 ∂seedLaw k) =
      if i < p then populationVariance data else 0 := by
  by_cases hi : i < p
  · have h := observation_variance hk hkp data ⟨i, hi⟩
    rw [ProbabilityTheory.variance_eq_integral (by stoch_measurability),
      observation_expectation hk hkp] at h
    simpa only [centeredObservation, hi, ↓reduceDIte, ↓reduceIte] using h
  · simp [centeredObservation, hi]

/-- The variance budget counts the used counters exactly; zero padding has
zero variance, including when a dyadic epoch crosses the prime horizon. -/
theorem total_variance {k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p)
    (data : Fin p → ℝ) (n : Nat) :
    RademacherMenshov.blockSum
      (fun i => ∫ seed, (centeredObservation (k := k) data i seed)^2 ∂seedLaw k) 0 n =
      (min n p : Nat) * populationVariance data := by
  simp only [RademacherMenshov.blockSum, Nat.zero_add, centered_second_moment hk hkp]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range n).filter (fun i => i < p) = Finset.range (min n p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [hfilter]
  simp

theorem maximum_second_moment (hp : 4 ≤ p) (data : Fin p → ℝ) (n : Nat) :
    (∫ seed, LimitedMaximal.maximumPrefixSq
      (fun i => centeredObservation (k := 4) data i seed) 0 n ∂seedLaw 4) ≤
      66 * (min n p : Nat) * populationVariance data := by
  simpa only [total_variance (by decide) hp, mul_assoc] using
    LimitedMaximal.maximum_second_moment (centered_four_wise hp data) 0 n

theorem maximal_tail (hp : 4 ≤ p) (data : Fin p → ℝ) (n : Nat) (t : ℝ) (ht : 0 < t) :
    (seedLaw 4).real {seed | ∃ j : Nat, j ≤ n ∧ t ≤
      |RademacherMenshov.blockSum (fun i => centeredObservation (k := 4) data i seed) 0 j|} ≤
      66 * (min n p : Nat) * populationVariance data / t^2 := by
  simpa only [total_variance (by decide) hp, mul_assoc] using
    LimitedMaximal.maximal_tail (centered_four_wise hp data) 0 n t ht

end Stochastic.PolynomialGenerator
