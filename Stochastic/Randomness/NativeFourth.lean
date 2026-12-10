-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativeConfidence
public import Stochastic.Statistics.FourthStitch

@[expose] public section

/-! Executed fourth-moment anytime mean estimation. The source is decoded
once into four polynomial coefficients; the same two-word seed supplies
every prefix. Range/count preflight proves forward Float error and finiteness.
Stopping uses the computed confidence radius or interval sign, never an
oracle population mean. -/

namespace Stochastic.NativeFourth

open MeasureTheory ProbabilityTheory NativeAnytime
open scoped ENNReal

abbrev Coefficients := PolynomialSeeds.Coefficients 2

variable {m : Nat} {input : Fin m → Input.Number}

def radius (profile : Numeric.InputProfile input) (D n : Nat) : ℚ :=
  FourthStitch.radius (statRange profile) D n+numericalRadius profile n+biasAllowance profile

def done (profile : Numeric.InputProfile input) (D : Nat) (rule : Rule) (state : State) : Bool :=
  if state.count = 0 then false else
    match rule with
    | .precision epsilon => decide (radius profile D state.count ≤ epsilon)
    | .sign => decide (radius profile D state.count < |Numeric.IEEE.observed state.mean|)
    | .horizon => false

def run {profile : Numeric.InputProfile input} {N : Nat} (plan : Plan profile N)
    (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients) : Stopped State :=
  CounterFold.scan (step (Residue.expand hm profile.values)) (done profile D rule)
    (PolynomialGenerator.index seed) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial

def seededRun {profile : Numeric.InputProfile input} {N : Nat} (plan : Plan profile N)
    (hm : 0 < m) (D : Nat) (rule : Rule) (source : EntropyVector.Words 2) : Option (Stopped State) :=
  (PolynomialSeeds.decode source).map (run plan hm D rule)

theorem run_steps {profile : Numeric.InputProfile input} {N : Nat} (plan : Plan profile N)
    (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients) :
    (run plan hm D rule seed).steps ≤ N := CounterFold.scan_steps _ _ _ _ _ _ _

theorem run_prefix {profile : Numeric.InputProfile input} {N : Nat} (plan : Plan profile N)
    (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients) :
    (run plan hm D rule seed).value.count = (run plan hm D rule seed).steps ∧
      (run plan hm D rule seed).steps ≤ N ∧
      (run plan hm D rule seed).value.mean =
        estimate .fourWise (run plan hm D rule seed).steps
          ((run_steps plan hm D rule seed).trans plan.field_horizon) (Residue.expand hm profile.values) seed := by
  let data : Fin Seed64.prime → Numeric.Budget.Value := Residue.expand hm profile.values
  have hprefix := CounterFold.scan_prefix (step data) (done profile D rule)
    (PolynomialGenerator.index seed) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial
  have hs := CounterFold.scan_steps (step data) (done profile D rule)
    (PolynomialGenerator.index seed) N 0 (by simpa only [Nat.zero_add] using plan.field_horizon) initial
  have hc : (run plan hm D rule seed).value.count = (run plan hm D rule seed).steps := by
    change State.count ((CounterFold.scan _ _ _ _ _ _ _).value) = _
    rw [hprefix,fold_count]
    simp only [initial,Nat.zero_add,run,data]
  refine ⟨hc,hs,?_⟩
  unfold State.mean
  rw [hc]
  change State.total ((CounterFold.scan _ _ _ _ _ _ _).value) / _ = _
  rw [hprefix,fold_total]
  rfl

theorem run_halted {profile : Numeric.InputProfile input} {N : Nat} (plan : Plan profile N)
    (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients)
    (h : (run plan hm D rule seed).halted = true) : done profile D rule (run plan hm D rule seed).value = true :=
  CounterFold.scan_halted _ _ _ _ _ _ _ h

theorem run_finite {profile : Numeric.InputProfile input} {N : Nat} (plan : Plan profile N)
    (hm : 0 < m) (D : Nat) (rule : Rule) (seed : Coefficients)
    (hn : 0 < (run plan hm D rule seed).value.count) :
    (run plan hm D rule seed).value.mean.isFinite = true := by
  have hp := run_prefix plan hm D rule seed
  rw [hp.2.2]
  exact estimate_finite .fourWise plan hm _ (by rwa [hp.1] at hn) hp.2.1 seed

private theorem wrong_prefix_inclusion {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D n : Nat) (hn : 0 < n) (hnN : n ≤ N) (seed : Coefficients)
    (hwrong : (radius profile D n : ℝ) ≤
      |(Numeric.IEEE.observed (estimate .fourWise n (hnN.trans plan.field_horizon)
          (Residue.expand hm profile.values) seed) : ℝ) -
        (rationalPopulationMean (fun j => (input j).rational) : ℝ)|) :
    (FourthStitch.threshold (statRange profile) D n.log2 : ℝ) ≤
      |RademacherMenshov.blockSum (fun i => PolynomialGenerator.centeredObservation
        (fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ)) i seed) 0 n| := by
  let data : Fin Seed64.prime → ℝ :=
    fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ)
  let output : ℝ := Numeric.IEEE.observed (estimate .fourWise n (hnN.trans plan.field_horizon)
    (Residue.expand hm profile.values) seed)
  let realMean := CounterFold.evaluate MeanOps.real n (hnN.trans plan.field_horizon)
    data (PolynomialGenerator.index seed)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := abs_sub_le output realMean (rationalPopulationMean (fun j => (input j).rational) : ℝ)
  have hb := abs_sub_le realMean (populationMean data)
    (rationalPopulationMean (fun j => (input j).rational) : ℝ)
  have hnum := numerical_error .fourWise plan hm n hn hnN seed
  have hpop := population_bias profile hm
  have hmean : (FourthStitch.radius (statRange profile) D n : ℝ) ≤ |realMean-populationMean data| := by
    simp only [radius,Rat.cast_add] at hwrong
    change |output-realMean| ≤ (numericalRadius profile n : ℝ) at hnum
    change |populationMean data-(rationalPopulationMean (fun j => (input j).rational) : ℝ)| ≤
      (biasAllowance profile : ℝ) at hpop
    linarith
  have he := centered_mean_error hn (hnN.trans plan.field_horizon) data seed
  change realMean-populationMean data = _ at he
  rw [he,abs_div,abs_of_pos hnR] at hmean
  have hdiv : (FourthStitch.threshold (statRange profile) D n.log2 : ℝ)/n ≤
      |RademacherMenshov.blockSum (fun i => PolynomialGenerator.centeredObservation data i seed) 0 n|/n := by
    simpa only [FourthStitch.radius,Rat.cast_div,Rat.cast_natCast] using hmean
  simpa only [data] using (div_le_div_iff_of_pos_right hnR).mp hdiv

/-- Simultaneous native coverage including decimal conversion, residue bias,
underflow and accumulated forward rounding. -/
theorem simultaneous_native_bound {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (hD : 0 < D) :
    (PolynomialGenerator.seedLaw 4).real {seed | ∃ n : Nat, ∃ _hn : 0 < n, ∃ hnN : n ≤ N,
      (radius profile D n : ℝ) ≤
        |(Numeric.IEEE.observed (estimate .fourWise n (hnN.trans plan.field_horizon)
          (Residue.expand hm profile.values) seed) : ℝ) -
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤ (epochCount N : ℝ)/(D : ℝ) := by
  let data : Fin Seed64.prime → ℝ :=
    fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ)
  apply (measureReal_mono (μ := PolynomialGenerator.seedLaw 4)
    (show _ ⊆ {seed | ∃ n : Nat, 0 < n ∧ n < 2^(epochCount N) ∧
      (FourthStitch.threshold (statRange profile) D n.log2 : ℝ) ≤
        |RademacherMenshov.blockSum (fun i => PolynomialGenerator.centeredObservation data i seed) 0 n|}
      from ?_)).trans
    (FourthStitch.stitched_bound (by norm_num [Seed64.prime]) data (statRange profile)
      (statRange_positive profile) (fun i => by
        dsimp [data,Residue.expand]
        exact_mod_cast statRange_bound profile (Residue.row m hm i.val)) (epochCount N) D hD)
  rintro seed ⟨n,hn,hnN,hbad⟩
  exact ⟨n,hn,hnN.trans_lt (before_epochCount N),wrong_prefix_inclusion plan hm D n hn hnN seed hbad⟩

theorem stopped_native_bound {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (hD : 0 < D) (rule : Rule) :
    (PolynomialGenerator.seedLaw 4).real {seed |
      0 < (run plan hm D rule seed).value.count ∧
      (radius profile D (run plan hm D rule seed).value.count : ℝ) ≤
        |(Numeric.IEEE.observed (run plan hm D rule seed).value.mean : ℝ) -
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} ≤ (epochCount N : ℝ)/(D : ℝ) := by
  apply (measureReal_mono (μ := PolynomialGenerator.seedLaw 4)
    (show _ ⊆ {seed | ∃ n : Nat, ∃ hn : 0 < n, ∃ hnN : n ≤ N,
      (radius profile D n : ℝ) ≤ |(Numeric.IEEE.observed
        (estimate .fourWise n (hnN.trans plan.field_horizon) (Residue.expand hm profile.values) seed) : ℝ) -
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|} from ?_)).trans
    (simultaneous_native_bound plan hm D hD)
  rintro seed ⟨hn,hbad⟩
  have hp := run_prefix plan hm D rule seed
  refine ⟨_,hn,by rw [hp.1]; exact hp.2.1,?_⟩
  simpa only [hp.1,hp.2.2] using hbad

/-- The actual two-word decoder and stopped forward Float fold. Rejected
word vectors are retained as a separate exactly bounded outcome. -/
theorem seeded_stopped_bound {profile : Numeric.InputProfile input} {N : Nat}
    (plan : Plan profile N) (hm : 0 < m) (D : Nat) (hD : 0 < D) (rule : Rule) :
    (EntropyVector.seedProgram 2).law.toOuterMeasure {source |
      Seed64.supported (fun result : Stopped State => 0 < result.value.count ∧
        (radius profile D result.value.count : ℝ) ≤ |(Numeric.IEEE.observed result.value.mean : ℝ)-
          (rationalPopulationMean (fun j => (input j).rational) : ℝ)|) (seededRun plan hm D rule source)} ≤
      ENNReal.ofReal ((epochCount N : ℝ)/(D : ℝ)) := by
  have hset : {source | Seed64.supported (fun result : Stopped State => 0 < result.value.count ∧
      (radius profile D result.value.count : ℝ) ≤ |(Numeric.IEEE.observed result.value.mean : ℝ)-
        (rationalPopulationMean (fun j => (input j).rational) : ℝ)|) (seededRun plan hm D rule source)} =
      {source | Seed64.supported (fun seed => 0 < (run plan hm D rule seed).value.count ∧
        (radius profile D (run plan hm D rule seed).value.count : ℝ) ≤
          |(Numeric.IEEE.observed (run plan hm D rule seed).value.mean : ℝ)-
            (rationalPopulationMean (fun j => (input j).rational) : ℝ)|) (PolynomialSeeds.decode source)} := by
    ext source
    cases hs : PolynomialSeeds.decode source <;> simp [seededRun,hs,Seed64.supported]
  rw [hset]
  apply (PolynomialSeeds.supported_event_le 2 _).trans
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure]
  change (PolynomialGenerator.seedLaw 4) _ ≤ _
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (stopped_native_bound plan hm D hD rule)

end Stochastic.NativeFourth
