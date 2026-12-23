-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.Walsh.Timeline
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Analysis.PSeries
@[expose] public section

namespace Stochastic.WalshTimeline
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

def localSpike (k : Nat) : Set (LevelSeed k) := {seed | ∃ r, seed.1 = offset k r}

def spikeSet (k : Nat) : Set Source := {ω | spike k ω}

theorem localSpike_measurable (k : Nat) : MeasurableSet (localSpike k) :=
  MeasurableSet.of_discrete

theorem spikeSet_measurable (k : Nat) : MeasurableSet (spikeSet k) :=
  (localSpike_measurable k).preimage (measurable_pi_apply k)

/-- The spike events are independent across levels because each uses
only its own independently sampled finite level seed. -/
theorem spikes_independent : iIndepSet spikeSet measure := by
  have independent := iIndepFun_infinitePi
    (P := fun k => (levelProgram k).law.toMeasure) (X := fun _ seed => seed)
    (fun _ => measurable_id)
  apply (iIndepSet_iff_meas_biInter spikeSet_measurable).mpr
  intro sites
  exact independent.meas_biInter (fun k _ =>
    MeasurableSpace.measurableSet_comap.mpr ⟨localSpike k, localSpike_measurable k, rfl⟩)

theorem spike_measure (k : Nat) :
    measure (spikeSet k) = (levelProgram k).law.toMeasure (localSpike k) := by
  have law := Measure.infinitePi_map_eval (fun k => (levelProgram k).law.toMeasure) k
  have applied := congrArg (fun μ : Measure (LevelSeed k) => μ (localSpike k)) law
  rw [Measure.map_apply (measurable_pi_apply k) (localSpike_measurable k)] at applied
  exact applied

/-- Exact probability under the infinite fresh-bit ensemble, derived from
the executed finite sampler at this level. -/
theorem spike_real (k : Nat) :
    measure.real (spikeSet k) = (WalshSchedule.multiplicity k : ℝ) / (2 : ℝ)^k := by
  classical
  have finite := WalshLevel.spike_probability (offset k) (offset_injective k)
  rw [Program.expect_eq_integral] at finite
  have indicator :
      (fun seed : LevelSeed k => if (∃ r, seed.1 = offset k r) then (1 : ℝ) else 0) =
        (localSpike k).indicator (fun _ => (1 : ℝ)) := by
    funext seed
    by_cases active : ∃ r, seed.1 = offset k r
    · rw [ite_eq_left active, Set.indicator_of_mem (show seed ∈ localSpike k from active)]
    · rw [ite_eq_right active, Set.indicator_of_notMem (show seed ∉ localSpike k from active)]
  rw [indicator] at finite
  change (∫ seed, (localSpike k).indicator (fun _ => (1 : ℝ)) seed
    ∂(levelProgram k).law.toMeasure) = _ at finite
  rw [integral_indicator_const _ (localSpike_measurable k), smul_eq_mul, mul_one] at finite
  rw [measureReal_def, spike_measure, ← measureReal_def]
  exact finite

theorem spike_probability_lower (k : Nat) :
    1 / (2 * ((k : ℝ)+1)) ≤ measure.real (spikeSet k) := by
  rw [spike_real]
  exact WalshSchedule.probability_lower k

/-- The spike probability sum diverges by direct comparison with the
harmonic series; no independent-event density hypothesis is assumed. -/
theorem spike_tsum : (∑' k, measure (spikeSet k)) = ∞ := by
  by_contra finite
  have sum := ENNReal.summable_toReal finite
  have small : Summable (fun k : Nat => 1 / (2 * ((k : ℝ)+1))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) spike_probability_lower sum
  have harmonic : Summable (fun k : Nat => 1 / ((k : ℝ)+1)) := by
    apply (small.mul_left (2 : ℝ)).congr
    intro k
    field_simp
  have shifted : Summable (fun k : Nat => 1 / ((k+1 : Nat) : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using harmonic
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp shifted)

/-- Infinitely many exact level spikes occur with probability one. -/
theorem infinitely_many_spikes : measure (limsup spikeSet atTop) = 1 :=
  measure_limsup_eq_one spikeSet_measurable spikes_independent spike_tsum

theorem limsup_iff (ω : Source) : ω ∈ limsup spikeSet atTop ↔
    ∀ K : Nat, ∃ k, K ≤ k ∧ spike k ω := by
  simp only [mem_limsup_iff_frequently_mem, frequently_atTop, spikeSet, Set.mem_ofPred_eq]

end Stochastic.WalshTimeline
