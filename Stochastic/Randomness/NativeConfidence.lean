-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativeAnytime

@[expose] public section

namespace Stochastic.NativeAnytime

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {m : Nat} {input : Fin m → Input.Number}

/-- The centered prefix is exactly `n` times its real sample-mean error. -/
theorem centered_sum {p k n : Nat} [Fact p.Prime] (hnp : n ≤ p)
    (data : Fin p → ℝ) (seed : Fin k → Fin p) :
    RademacherMenshov.blockSum (fun i => PolynomialGenerator.centeredObservation data i seed) 0 n =
      (∑ i : Fin n, data (PolynomialGenerator.index seed (Fin.castLE hnp i))) -
        (n : ℝ)*populationMean data := by
  rw [RademacherMenshov.blockSum]
  simp only [Nat.zero_add, Finset.sum_range]
  have he (i : Fin n) : PolynomialGenerator.centeredObservation data i.val seed =
      data (PolynomialGenerator.index seed (Fin.castLE hnp i))-populationMean data := by
    have hi : i.val < p := i.isLt.trans_le hnp
    simp only [PolynomialGenerator.centeredObservation, hi, ↓reduceDIte]
    rfl
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem centered_mean_error {p k n : Nat} [Fact p.Prime] (hn : 0 < n) (hnp : n ≤ p)
    (data : Fin p → ℝ) (seed : Fin k → Fin p) :
    CounterFold.evaluate MeanOps.real n hnp data (PolynomialGenerator.index seed) - populationMean data =
      RademacherMenshov.blockSum (fun i => PolynomialGenerator.centeredObservation data i seed) 0 n /
        (n : ℝ) := by
  rw [CounterFold.evaluate_real, centered_sum hnp]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem estimate_finite (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (n : Nat) (hn : 0 < n) (hnN : n ≤ N)
    (seed : Coefficients order) :
    (estimate order n (hnN.trans plan.field_horizon) (Residue.expand hm profile.values) seed).isFinite = true :=
  (Numeric.IEEE.counter_mean_roundoff (hnN.trans plan.field_horizon) (plan.numerical n hn hnN)
    (Residue.expand hm profile.values)
    (fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ))
    (fun i => profile.represented_bound (Residue.row m hm i.val))
    (fun i => profile.related (Residue.row m hm i.val))
    (fun i => profile.conversion_bound (Residue.row m hm i.val))
    (PolynomialGenerator.index seed)).1

theorem numerical_error (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (n : Nat) (hn : 0 < n) (hnN : n ≤ N)
    (seed : Coefficients order) :
    |(Numeric.IEEE.observed (estimate order n (hnN.trans plan.field_horizon)
      (Residue.expand hm profile.values) seed) : ℝ) -
        CounterFold.evaluate MeanOps.real n (hnN.trans plan.field_horizon)
          (fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ))
          (PolynomialGenerator.index seed)| ≤ (numericalRadius profile n : ℝ) := by
  have h := (Numeric.IEEE.counter_mean_roundoff (hnN.trans plan.field_horizon) (plan.numerical n hn hnN)
    (Residue.expand hm profile.values)
    (fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ))
    (fun i => profile.represented_bound (Residue.row m hm i.val))
    (fun i => profile.related (Residue.row m hm i.val))
    (fun i => profile.conversion_bound (Residue.row m hm i.val))
    (PolynomialGenerator.index seed)).2
  simpa only [estimate, Numeric.IEEE.observed_cast, Numeric.IEEE.MeanPlan.radius,
    Plan.numerical, numericalRadius] using h

theorem population_bias (profile : Numeric.InputProfile input) (hm : 0 < m) :
    |populationMean (fun i : Fin Seed64.prime => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ)) -
      (rationalPopulationMean (fun j => (input j).rational) : ℝ)| ≤ (biasAllowance profile : ℝ) := by
  have h := Statistics.residue_bias_le Seed64.prime m Seed64.prime_isPrime.pos hm
    (fun j => (input j).rational) (statRange profile) (statRange_positive profile).le
    (statRange_bound profile)
  have h' : |(Residue.mean Seed64.prime m hm (fun j => (input j).rational) : ℝ) -
      (rationalPopulationMean (fun j => (input j).rational) : ℝ)| ≤ (biasAllowance profile : ℝ) := by
    unfold biasAllowance
    exact_mod_cast h
  rwa [Residue.mean_eq, rationalPopulationMean_cast] at h'

private theorem wrong_prefix_inclusion (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D n : Nat) (hn : 0 < n) (hnN : n ≤ N)
    (seed : Coefficients order)
    (hwrong : (radius order profile D n : ℝ) ≤
      |(Numeric.IEEE.observed (estimate order n (hnN.trans plan.field_horizon)
          (Residue.expand hm profile.values) seed) : ℝ) -
        (rationalPopulationMean (fun j => (input j).rational) : ℝ)|) :
    (FiniteStitch.threshold order (statRange profile) D n.log2 : ℝ) ≤
      |RademacherMenshov.blockSum (fun i => PolynomialGenerator.centeredObservation
        (fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ)) i seed) 0 n| := by
  let data : Fin Seed64.prime → ℝ :=
    fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ)
  let output : ℝ := Numeric.IEEE.observed (estimate order n (hnN.trans plan.field_horizon)
    (Residue.expand hm profile.values) seed)
  let realMean := CounterFold.evaluate MeanOps.real n (hnN.trans plan.field_horizon)
    data (PolynomialGenerator.index seed)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := abs_sub_le output realMean (rationalPopulationMean (fun j => (input j).rational) : ℝ)
  have hb := abs_sub_le realMean (populationMean data)
    (rationalPopulationMean (fun j => (input j).rational) : ℝ)
  have hnum := numerical_error order plan hm n hn hnN seed
  have hpop := population_bias profile hm
  have hmean : (FiniteStitch.radius order (statRange profile) D n : ℝ) ≤
      |realMean-populationMean data| := by
    simp only [radius, Rat.cast_add] at hwrong
    change |output-realMean| ≤ (numericalRadius profile n : ℝ) at hnum
    change |populationMean data - (rationalPopulationMean (fun j => (input j).rational) : ℝ)| ≤
      (biasAllowance profile : ℝ) at hpop
    linarith
  change (FiniteStitch.threshold order (statRange profile) D n.log2 : ℝ) ≤ _
  have he := centered_mean_error hn (hnN.trans plan.field_horizon) data seed
  change realMean-populationMean data = _ at he
  rw [he, abs_div, abs_of_pos hnR] at hmean
  have hdiv : (FiniteStitch.threshold order (statRange profile) D n.log2 : ℝ) / n ≤
      |RademacherMenshov.blockSum (fun i => PolynomialGenerator.centeredObservation data i seed) 0 n| / n := by
    simpa only [FiniteStitch.radius, Rat.cast_div, Rat.cast_natCast] using hmean
  simpa only [data] using (div_le_div_iff_of_pos_right hnR).mp hdiv

theorem model_stitched_bound (order : Order) (data : Fin Seed64.prime → ℝ)
    (R : ℚ) (hR : 0 < R) (hdata : ∀ i, |data i| ≤ (R : ℝ)) (J D : Nat) (hD : 0 < D) :
    (PolynomialGenerator.seedLaw (words order*2)).real {seed | ∃ n : Nat, 0 < n ∧ n < 2^J ∧
      (FiniteStitch.threshold order R D n.log2 : ℝ) ≤ |RademacherMenshov.blockSum
        (fun i => PolynomialGenerator.centeredObservation data i seed) 0 n|} ≤ (J : ℝ)/(D : ℝ) := by
  cases order with
  | pairwise =>
    exact PolynomialGenerator.pairwise_stitched_bound (p := Seed64.prime) data R hR hdata J D hD
  | fourWise =>
    exact FiniteStitch.fourwise_stitched_bound (p := Seed64.prime)
      (by norm_num [Seed64.prime]) data R hR hdata J D hD

/-- Coverage simultaneously at every positive native prefix. Numeric error,
decimal conversion and residue bias are paid in the executable radius.
The input/profile and horizon are fixed before the seed is drawn. -/
theorem simultaneous_native_bound (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (hD : 0 < D) :
    (PolynomialGenerator.seedLaw (words order*2)).real {seed | ∃ n : Nat, ∃ _hn : 0 < n, ∃ hnN : n ≤ N,
      (radius order profile D n : ℝ) ≤
        |(Numeric.IEEE.observed (estimate order n (hnN.trans plan.field_horizon)
          (Residue.expand hm profile.values) seed) : ℝ) -
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤ (epochCount N : ℝ)/(D : ℝ) := by
  let data : Fin Seed64.prime → ℝ :=
    fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ)
  apply (measureReal_mono (μ := PolynomialGenerator.seedLaw (words order*2))
    (show _ ⊆ {seed | ∃ n : Nat, 0 < n ∧ n < 2^(epochCount N) ∧
      (FiniteStitch.threshold order (statRange profile) D n.log2 : ℝ) ≤
        |RademacherMenshov.blockSum (fun i => PolynomialGenerator.centeredObservation data i seed) 0 n|}
      from ?_)).trans
    (model_stitched_bound order data (statRange profile) (statRange_positive profile)
      (fun i => by
        dsimp [data, Residue.expand]
        exact_mod_cast statRange_bound profile (Residue.row m hm i.val)) (epochCount N) D hD)
  rintro seed ⟨n, hn, hnN, hbad⟩
  refine ⟨n, hn, ?_, wrong_prefix_inclusion order plan hm D n hn hnN seed hbad⟩
  exact hnN.trans_lt (before_epochCount N)

/-- An arbitrary executed stopping rule inherits simultaneous coverage at its
reported positive count, without a martingale optional-stopping premise. -/
theorem stopped_native_bound (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (hD : 0 < D) (rule : Rule) :
    (PolynomialGenerator.seedLaw (words order*2)).real {seed |
      0 < (run order plan hm D rule seed).value.count ∧
      (radius order profile D (run order plan hm D rule seed).value.count : ℝ) ≤
        |(Numeric.IEEE.observed (run order plan hm D rule seed).value.mean : ℝ) -
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤ (epochCount N : ℝ)/(D : ℝ) := by
  apply (measureReal_mono (μ := PolynomialGenerator.seedLaw (words order*2))
    (show _ ⊆ {seed | ∃ n : Nat, ∃ hn : 0 < n, ∃ hnN : n ≤ N,
      (radius order profile D n : ℝ) ≤ |(Numeric.IEEE.observed
        (estimate order n (hnN.trans plan.field_horizon) (Residue.expand hm profile.values) seed) : ℝ) -
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} from ?_)).trans
    (simultaneous_native_bound order plan hm D hD)
  rintro seed ⟨hn, hbad⟩
  have hp := run_prefix order plan hm D rule seed
  refine ⟨_, hn, by rw [hp.1]; exact hp.2.1, ?_⟩
  simpa only [hp.1, hp.2.2] using hbad

/-- The whole uniform word law bounds successful wrong output. Rejected
word vectors remain a separate outcome with exact `PolynomialSeeds.failure_mass`.
This theorem applies to the actual decoder and forward native stopping run. -/
theorem seeded_stopped_bound (order : Order) {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (hD : 0 < D) (rule : Rule) :
    (EntropyVector.seedProgram (words order)).law.toOuterMeasure {source |
      Seed64.supported (fun result : Stopped State => 0 < result.value.count ∧
        (radius order profile D result.value.count : ℝ) ≤
          |(Numeric.IEEE.observed result.value.mean : ℝ) -
            (rationalPopulationMean (fun j => (input j).rational) : ℝ)|)
        (seededRun order plan hm D rule source)} ≤ ENNReal.ofReal ((epochCount N : ℝ)/(D : ℝ)) := by
  have hset : {source | Seed64.supported (fun result : Stopped State => 0 < result.value.count ∧
      (radius order profile D result.value.count : ℝ) ≤ |(Numeric.IEEE.observed result.value.mean : ℝ) -
        (rationalPopulationMean (fun j => (input j).rational) : ℝ)|)
      (seededRun order plan hm D rule source)} =
    {source | Seed64.supported (fun seed => 0 < (run order plan hm D rule seed).value.count ∧
      (radius order profile D (run order plan hm D rule seed).value.count : ℝ) ≤
        |(Numeric.IEEE.observed (run order plan hm D rule seed).value.mean : ℝ) -
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|) (PolynomialSeeds.decode source)} := by
    ext source
    cases hs : PolynomialSeeds.decode source <;> simp [seededRun, hs, Seed64.supported]
  rw [hset]
  apply (PolynomialSeeds.supported_event_le (words order) _).trans
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure]
  change (PolynomialGenerator.seedLaw (words order*2)) _ ≤ _
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (stopped_native_bound order plan hm D hD rule)

end Stochastic.NativeAnytime
