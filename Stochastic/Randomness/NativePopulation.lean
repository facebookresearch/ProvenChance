-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativeMedian
public import Stochastic.Numeric.InputProfile

@[expose] public section

namespace Stochastic.NativeMedian

open MeasureTheory
open scoped ENNReal

def biasAllowance {m : Nat} {input : Fin m → Input.Number}
    (profile : Numeric.InputProfile input) : ℚ :=
  2 * (m : ℚ) * (profile.range + profile.conversion) / Seed64.prime

def threshold {m n : Nat} {input : Fin m → Input.Number}
    (profile : Numeric.InputProfile input) (setup : profile.MeanSetup n) (ε : ℚ) : ℚ :=
  ε + setup.numerical.radius + biasAllowance profile

/-- Sufficient precision, based only on the known input range. It does not
plug an empirical variance into a population-variance theorem. -/
def precision {m : Nat} {input : Fin m → Input.Number}
    (profile : Numeric.InputProfile input) (n : Nat) (ε : ℚ) : Prop :=
  4 * (profile.range + profile.conversion)^2 ≤ (n : ℚ) * ε^2 / 4

instance {m : Nat} {input : Fin m → Input.Number} (profile : Numeric.InputProfile input)
    (n : Nat) (ε : ℚ) : Decidable (precision profile n ε) := inferInstanceAs (Decidable (_ ≤ _))

/-- The reported interval covers the original decimal population mean under
the whole word-vector law. Residue bias, conversion and native rounding are
all included. Failed decoding is an explicit outcome, outside successful
wrong output; its exact probability is `FieldSeeds.failure_mass`. -/
theorem population_bound {m n : Nat} (hm : 0 < m) (input : Fin m → Input.Number)
    (profile : Numeric.InputProfile input) (setup : profile.MeanSetup n)
    (hnp : n ≤ Seed64.prime) (b : Nat) (ε : ℚ) (hε : 0 < ε)
    (hprecision : precision profile n ε) :
    (EntropyVector.seedProgram (2*b+1)).law.toOuterMeasure {words |
      Seed64.supported (fun output : ℚ =>
        (threshold profile setup ε : ℝ) ≤ |(output : ℝ) -
          (rationalPopulationMean (fun i => (input i).rational) : ℝ)|)
        (seededEvaluate b n hnp (Residue.expand hm profile.values) words)} ≤
      ENNReal.ofReal (((8/9 : ℚ)^(2*b+1) : ℚ) : ℝ) := by
  let exact : Fin Seed64.prime → ℝ :=
    fun i => ((Residue.expand hm (fun j => (input j).rational) i : ℚ) : ℝ)
  have hR : ∀ i, |exact i| ≤ (profile.range + profile.conversion : ℚ) := by
    intro i
    dsimp [exact, Residue.expand]
    exact_mod_cast profile.exact_bound (Residue.row m hm i.val)
  have hv := Statistics.populationVariance_le Seed64.prime_isPrime.pos exact
    (profile.range + profile.conversion : ℚ)
    (Rat.cast_nonneg.mpr (add_nonneg profile.range_nonneg profile.conversion_nonneg)) hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast setup.numerical.positive
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hp : populationVariance exact / ((n : ℝ) * (ε : ℝ)^2) ≤ 1/4 := by
    apply (div_le_iff₀ (mul_pos hnR (sq_pos_of_pos hεR))).mpr
    have hpR : 4 * ((profile.range : ℝ) + profile.conversion)^2 ≤
        (n : ℝ) * (ε : ℝ)^2 / 4 := by exact_mod_cast hprecision
    push_cast at hv
    linarith
  have hb := Statistics.residue_bias_le Seed64.prime m Seed64.prime_isPrime.pos hm
    (fun i => (input i).rational) (profile.range + profile.conversion)
    (add_nonneg profile.range_nonneg profile.conversion_nonneg) profile.exact_bound
  have hbR : |populationMean exact -
      (rationalPopulationMean (fun i => (input i).rational) : ℝ)| ≤
        (biasAllowance profile : ℝ) := by
    have hb' : |(Residue.mean Seed64.prime m hm (fun i => (input i).rational) : ℝ) -
        (rationalPopulationMean (fun i => (input i).rational) : ℝ)| ≤
          (biasAllowance profile : ℝ) := by
      unfold biasAllowance
      exact_mod_cast hb
    rw [Residue.mean_eq, rationalPopulationMean_cast] at hb'
    exact hb'
  apply (OuterMeasure.mono _ (show {words |
      Seed64.supported (fun output : ℚ => (threshold profile setup ε : ℝ) ≤
        |(output : ℝ) - (rationalPopulationMean (fun i => (input i).rational) : ℝ)|)
        (seededEvaluate b n hnp (Residue.expand hm profile.values) words)} ⊆
      {words | Seed64.supported (fun output : ℚ => (ε : ℝ) + setup.numerical.radius ≤
        |(output : ℝ) - populationMean exact|)
        (seededEvaluate b n hnp (Residue.expand hm profile.values) words)} from ?_)).trans
    (seeded_bound b n hnp setup.numerical (Residue.expand hm profile.values) exact
      (fun i => by simpa only [setup.range_eq, Residue.expand] using
        profile.represented_bound (Residue.row m hm i.val))
      (fun i => profile.related (Residue.row m hm i.val))
      (fun i => by simpa only [setup.conversion_eq, Residue.expand] using
        profile.conversion_bound (Residue.row m hm i.val))
      ε hεR hp)
  intro words hw
  cases ho : seededEvaluate b n hnp (Residue.expand hm profile.values) words with
  | none => simp [ho, Seed64.supported] at hw
  | some output =>
    simp only [Set.mem_ofPred_eq, ho, Seed64.supported, Option.elim_some,
      threshold, Rat.cast_add] at hw ⊢
    have ht := abs_sub_le (output : ℝ) (populationMean exact)
      (rationalPopulationMean (fun i => (input i).rational) : ℝ)
    linarith

end Stochastic.NativeMedian
