-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.SplitMix
public import Stochastic.Sampling.GaussianBlocks

@[expose] public section

namespace Stochastic.SplitMix

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable def seedLaw : Measure UInt64 := seedProgram.law.toMeasure

instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

theorem fin_seed_law : seedProgram.law.map finEquiv = uniformLaw UInt64.size (by decide) := by
  rw [seedProgram, Program.law_map, Program.law_uniform, PMF.map_comp]
  have hfun : (finEquiv ∘ finEquiv.symm) = (id : Fin UInt64.size → Fin UInt64.size) :=
    funext finEquiv.apply_symm_apply
  rw [hfun, PMF.map_id]

theorem word_measure (n : Nat) : seedLaw.map (fun seed => (wordAt seed n).1) = seedLaw := by
  rw [seedLaw, PMF.toMeasure_map _ _ Measurable.of_discrete, word_law]

theorem word_event (n : Nat) (s : Set UInt64) :
    seedLaw {seed | (wordAt seed n).1 ∈ s} = seedLaw s := by
  have h := congrArg (fun m : Measure UInt64 => m s) (word_measure n)
  simpa only [Measure.map_apply Measurable.of_discrete (by stoch_measurability), Set.preimage] using h

/-- The actual consecutive-word stream is not independent, despite having
exactly uniform marginals. Equal consecutive words have probability zero,
whereas independent uniform words have positive collision probability. -/
theorem consecutive_not_independent (n : Nat) :
    ¬ IndepFun (fun seed => (wordAt seed n).1)
      (fun seed => (wordAt seed (n+1)).1) seedLaw := by
  intro h
  have he := h.measure_inter_preimage_eq_mul {(0 : UInt64)} {(0 : UInt64)}
    (measurableSet_singleton _) (measurableSet_singleton _)
  change seedLaw ({seed | (wordAt seed n).1 ∈ {(0 : UInt64)}} ∩
      {seed | (wordAt seed (n+1)).1 ∈ {(0 : UInt64)}}) =
    seedLaw {seed | (wordAt seed n).1 ∈ {(0 : UInt64)}} *
      seedLaw {seed | (wordAt seed (n+1)).1 ∈ {(0 : UInt64)}} at he
  have hempty : ({seed | (wordAt seed n).1 ∈ ({(0 : UInt64)} : Set UInt64)} ∩
      {seed | (wordAt seed (n+1)).1 ∈ ({(0 : UInt64)} : Set UInt64)} : Set UInt64) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro seed hs
    exact consecutive_words_ne seed n ((Set.mem_singleton_iff.mp hs.1).trans
      (Set.mem_singleton_iff.mp hs.2).symm)
  rw [hempty, measure_empty, word_event, word_event] at he
  have hp : 0 < seedLaw {(0 : UInt64)} := by
    rw [seedLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), seed_mass]
    simp
  exact (mul_ne_zero hp.ne' hp.ne') he.symm

/-- The actual stream is unbiased for every word observable under a uniform
initial seed. No variance reduction by `1/N` is asserted without independence. -/
theorem observation_expectation (n : Nat) (f : UInt64 → ℝ) :
    (∫ seed, f (wordAt seed n).1 ∂seedLaw) =
      populationMean (fun i : Fin UInt64.size => f (finEquiv.symm i)) := by
  rw [← integral_map (φ := fun seed => (wordAt seed n).1) (f := f)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable,
    word_measure]
  have hm : seedLaw = (uniformLaw UInt64.size (by decide)).toMeasure.map finEquiv.symm := by
    rw [seedLaw, seedProgram, Program.law_map, Program.law_uniform,
      PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [hm, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable]
  exact uniform_expectation (by decide) _

/-- A finite-horizon failure union only uses the proved marginals. It remains
valid for this correlated deterministic stream. -/
theorem failure_union (N : Nat) (bad : Fin N → Set UInt64) :
    seedLaw (⋃ i : Fin N, {seed | (wordAt seed i.val).1 ∈ bad i}) ≤
      ∑ i : Fin N, seedLaw (bad i) := by
  apply (measure_iUnion_le _).trans_eq
  rw [tsum_fintype]
  simp only [word_event]

theorem gaussian_word_law (n : Nat) (radius : ℚ)
    (table : GaussianBlocks.Table UInt64.size radius) :
    seedProgram.law.map (fun seed => GaussianBlocks.output table ((wordAt seed n).1.toFin)) =
      (GaussianBlocks.implementation UInt64.size (by decide) radius table).law := by
  have hfun : (fun seed => GaussianBlocks.output table ((wordAt seed n).1.toFin)) =
      (GaussianBlocks.output table) ∘ finEquiv ∘ (fun seed => (wordAt seed n).1) := rfl
  rw [hfun, ← PMF.map_comp, ← PMF.map_comp, word_law, fin_seed_law,
    GaussianBlocks.implementation, Program.law_map, Program.law_uniform]

theorem gaussian_failure (n : Nat) (radius : ℚ)
    (table : GaussianBlocks.Table UInt64.size radius) :
    seedLaw {seed | GaussianBlocks.output table ((wordAt seed n).1.toFin) = none} =
      (GaussianBlocks.failureCount table : ENNReal)/UInt64.size := by
  have h := congrArg (fun law : PMF (Option ℚ) => law none) (gaussian_word_law n radius table)
  rw [GaussianBlocks.failure_mass] at h
  have hm : (seedProgram.law.map (fun seed =>
      GaussianBlocks.output table ((wordAt seed n).1.toFin))).toMeasure {none} =
      seedLaw {seed | GaussianBlocks.output table ((wordAt seed n).1.toFin) = none} := by
    rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton none)]
    rfl
  rw [PMF.toMeasure_apply_singleton _ none (measurableSet_singleton none)] at hm
  exact hm.symm.trans h

theorem gaussian_failure_union (N : Nat) (radius : ℚ)
    (table : GaussianBlocks.Table UInt64.size radius) :
    seedLaw (⋃ i : Fin N, {seed | GaussianBlocks.output table ((wordAt seed i.val).1.toFin) = none}) ≤
      (N : ENNReal) * ((GaussianBlocks.failureCount table : ENNReal)/UInt64.size) := by
  apply (measure_iUnion_le _).trans_eq
  rw [tsum_fintype]
  simp only [gaussian_failure, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Stochastic.SplitMix
