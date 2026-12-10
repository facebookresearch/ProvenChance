-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Seed64
public import Stochastic.Randomness.Residue
public import Stochastic.Numeric.Total

@[expose] public section

namespace Stochastic.FiniteMean

open MeasureTheory
open scoped ENNReal BigOperators

def bias (m : Nat) (hm : 0 < m) (data : Fin m → ℚ) : ℚ :=
  |Residue.mean Seed64.prime m hm data - rationalPopulationMean data|

def probabilityBound (n m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (ε : ℚ) : ℚ :=
  min 1 (Residue.variance Seed64.prime m hm data / ((n : ℚ) * ε ^ 2))

theorem probabilityBound_nonneg (n m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (ε : ℚ) :
    0 ≤ probabilityBound n m hm data ε := by
  exact le_min (by norm_num) (div_nonneg (Residue.variance_nonneg _ _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))

/-- The actual finite-seed reference algorithm. Supported seeds run affine
counters; every other seed returns the exact empirical mean. -/
def reference (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (seed : UInt64) : ℚ :=
  Seed64.resolve (rationalPopulationMean data)
    (PairwiseGenerator.evaluate MeanOps.rational n hnp (Residue.expand hm data)) (Seed64.extract seed)

theorem supported_event_le (event : Fin Seed64.prime × Fin Seed64.prime → Prop) :
    SplitMix.seedProgram.law.toOuterMeasure {seed | Seed64.supported event (Seed64.extract seed)} ≤
      (PairwiseGenerator.seedProgram (p := Seed64.prime)).law.toOuterMeasure {pair | event pair} := by
  exact Seed64.transfer_supported SplitMix.seedProgram.law Seed64.extractedProgram.law
    (PairwiseGenerator.seedProgram (p := Seed64.prime)).law Seed64.extract
    Seed64.extracted_law.symm Seed64.extracted_mass_le event

private theorem residue_chebyshev {p : Nat} [Fact p.Prime]
    (n : Nat) (hn : 0 < n) (hnp : n ≤ p) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (ε : ℚ) (hε : 0 < ε) :
    (PairwiseGenerator.seedProgram (p := p)).law.toOuterMeasure {pair |
      ε ≤ |PairwiseGenerator.evaluate MeanOps.rational n hnp (Residue.expand hm data) pair -
        Residue.mean p m hm data|} ≤
      ENNReal.ofReal ((Residue.variance p m hm data / ((n : ℚ) * ε ^ 2) : ℚ) : ℝ) := by
  have h := PairwiseGenerator.rational_outer_chebyshev n hn hnp (Residue.expand hm data) ε hε
  simpa only [← Residue.mean_eq, ← Residue.variance_eq,
    Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using h

theorem bias_nonneg (m : Nat) (hm : 0 < m) (data : Fin m → ℚ) :
    0 ≤ bias m hm data := abs_nonneg _

/-- Transfer a model guarantee to a total decoder with exact fallback. The
probability masses and observables remain symbolic throughout this proof. -/
theorem fallback_bound {α β : Type*} (source : PMF α) (target : PMF β)
    (decode : α → Option β) (actual : α → ℚ) (model : β → ℚ)
    (center modelMean ε biasValue rawBound cappedBound : ℚ) (hε : 0 < ε)
    (hbias : |modelMean - center| ≤ biasValue)
    (hnone : ∀ value, decode value = none → actual value = center)
    (hsome : ∀ value result, decode value = some result → actual value = model result)
    (htransfer : ∀ event : β → Prop,
      source.toOuterMeasure {value | Seed64.supported event (decode value)} ≤
        target.toOuterMeasure {value | event value})
    (hmodel : target.toOuterMeasure {value | ε ≤ |model value - modelMean|} ≤
      ENNReal.ofReal (rawBound : ℝ))
    (hcap : cappedBound = min 1 rawBound) :
    source.toOuterMeasure {value | ε + biasValue ≤ |actual value - center|} ≤
      ENNReal.ofReal (cappedBound : ℝ) := by
  have hraw : source.toOuterMeasure {value | ε + biasValue ≤ |actual value - center|} ≤
      ENNReal.ofReal (rawBound : ℝ) := by
    apply (OuterMeasure.mono _ ?_).trans
      ((htransfer (fun value => ε ≤ |model value - modelMean|)).trans hmodel)
    intro value hvalue
    cases he : decode value with
    | none =>
        have hv := hnone value he
        have hb : 0 ≤ biasValue := (abs_nonneg _).trans hbias
        change ε + biasValue ≤ |actual value - center| at hvalue
        rw [hv, sub_self, abs_zero] at hvalue
        linarith
    | some result =>
        have hv := hsome value result he
        change Seed64.supported (fun result => ε ≤ |model result - modelMean|) (decode value)
        rw [he]
        change ε ≤ |model result - modelMean|
        change ε + biasValue ≤ |actual value - center| at hvalue
        rw [hv] at hvalue
        have ht := abs_sub_le (model result) modelMean center
        linarith
  have hone : source.toOuterMeasure {value | ε + biasValue ≤ |actual value - center|} ≤ 1 := by
    apply le_trans (OuterMeasure.mono _ (Set.subset_univ _))
    exact le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
  rw [hcap, Rat.cast_min, Rat.cast_one, ENNReal.ofReal_min, ENNReal.ofReal_one]
  exact le_min hone hraw

/-- An unconditional deviation bound under the uniform initial UInt64 seed
law. It uses pairwise independence, exact residue bias, and the total fallback;
the complete output stream is never identified with an IID stream. -/
theorem reference_bound (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime)
    (m : Nat) (hm : 0 < m) (data : Fin m → ℚ) (ε : ℚ) (hε : 0 < ε) :
    SplitMix.seedProgram.law.toOuterMeasure
      {seed | (ε + bias m hm data : ℚ) ≤ |reference n hnp m hm data seed - rationalPopulationMean data|} ≤
      ENNReal.ofReal (probabilityBound n m hm data ε : ℝ) := by
  apply fallback_bound SplitMix.seedProgram.law
    (PairwiseGenerator.seedProgram (p := Seed64.prime)).law Seed64.extract
    (reference n hnp m hm data)
    (PairwiseGenerator.evaluate MeanOps.rational n hnp (Residue.expand hm data))
    (rationalPopulationMean data) (Residue.mean Seed64.prime m hm data)
    ε (bias m hm data)
    (Residue.variance Seed64.prime m hm data / ((n : ℚ) * ε ^ 2))
    (probabilityBound n m hm data ε) hε
  · exact le_refl _
  · intro seed he
    exact Seed64.resolve_none _ _ (Seed64.extract seed) he
  · intro seed pair he
    exact Seed64.resolve_some _ _ (Seed64.extract seed) pair he
  · exact supported_event_le
  · exact residue_chebyshev n hn hnp m hm data ε hε
  · rfl

/-- Audited native arithmetic retains exactly the same rational reference. -/
def evaluate (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (seed : UInt64) : Numeric.Total :=
  Seed64.resolve (.exact (rationalPopulationMean (fun i => (data i).rational)))
    (fun pair => Numeric.total
      (PairwiseGenerator.evaluate MeanOps.audited n hnp (Residue.expand hm data) pair)) (Seed64.extract seed)

theorem evaluate_reference (n : Nat) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (seed : UInt64) :
    (evaluate n hnp m hm data seed).reference = reference n hnp m hm (fun i => (data i).rational) seed := by
  unfold evaluate reference
  rw [Seed64.resolve_map Numeric.Total.reference]
  apply Seed64.resolve_congr
  · rfl
  · intro pair
    rw [Numeric.total_reference, PairwiseGenerator.evaluate_hom MeanOps.audited MeanOps.rational
      Input.Number.rational MeanOps.audited_rational_hom]
    rfl

/-- Every result has a bound, including non-finite native arithmetic. An
exact fallback has radius zero; a Float result uses its actual error radius. -/
theorem evaluate_bound (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime)
    (m : Nat) (hm : 0 < m) (data : Fin m → Input.Number) (ε : ℚ) (hε : 0 < ε) :
    SplitMix.seedProgram.law.toOuterMeasure {seed |
      Numeric.Total.bad (rationalPopulationMean (fun i => (data i).rational))
        (ε + bias m hm (fun i => (data i).rational)) (evaluate n hnp m hm data seed)} ≤
      ENNReal.ofReal (probabilityBound n m hm (fun i => (data i).rational) ε : ℝ) := by
  exact Numeric.statistical_bound SplitMix.seedProgram.law (evaluate n hnp m hm data)
    (reference n hnp m hm (fun i => (data i).rational)) _ _ _
    (evaluate_reference n hnp m hm data) (reference_bound n hn hnp m hm _ ε hε)

end Stochastic.FiniteMean
