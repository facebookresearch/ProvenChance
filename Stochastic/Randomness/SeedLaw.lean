-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.SparseLaw
public import Stochastic.Randomness.FiniteMean

@[expose] public section

namespace Stochastic.SeedLaw

open MeasureTheory
open scoped ENNReal

abbrev Certificate (source : PMF UInt64) := LawCertificate source SplitMix.seedProgram.law

def uniformAtomMass : ℚ := (UInt64.size : ℚ)⁻¹

theorem uniformAtomMass_pos : 0 < uniformAtomMass := by
  apply inv_pos.mpr
  exact_mod_cast (show 0 < UInt64.size by decide)

theorem uniformAtomMass_ennreal : ENNReal.ofReal (uniformAtomMass : ℝ) =
    (UInt64.size : ENNReal)⁻¹ := by
  have hsize : 0 < (UInt64.size : ℝ) := by
    exact_mod_cast (show 0 < UInt64.size by decide)
  rw [uniformAtomMass, Rat.cast_inv, Rat.cast_natCast,
    ENNReal.ofReal_inv_of_pos hsize, ENNReal.ofReal_natCast]

theorem uniform_mass (seed : UInt64) :
    SplitMix.seedProgram.law seed = ENNReal.ofReal (uniformAtomMass : ℝ) :=
  (SplitMix.seed_mass seed).trans uniformAtomMass_ennreal.symm

def uniformCertificate : Certificate SplitMix.seedProgram.law where
  scale := 1
  slack := 0
  scale_nonneg := by norm_num
  slack_nonneg := le_refl _
  sound := by
    simpa only [Rat.cast_one, Rat.cast_zero, ENNReal.ofReal_one, ENNReal.ofReal_zero]
      using LawApproximation.exact SplitMix.seedProgram.law

/-- Compute a sharp certificate from a declared sparse seed model without
enumerating the 64-bit reference space. -/
def sparseCertificate (source : SparseLaw UInt64) (scale : ℚ) (hg : 0 ≤ scale) :
    Certificate source.pmf where
  scale := scale
  slack := source.excess scale uniformAtomMass
  scale_nonneg := hg
  slack_nonneg := source.excess_nonneg scale uniformAtomMass
  sound := source.approximation SplitMix.seedProgram.law scale uniformAtomMass hg
    uniformAtomMass_pos.le uniform_mass

theorem sparseCertificate_optimal (source : SparseLaw UInt64) (scale : ℚ) (hg : 0 ≤ scale)
    (other : Certificate source.pmf) (hscale : other.scale = scale) :
    (sparseCertificate source scale hg).slack ≤ other.slack :=
  source.certificate_optimal SplitMix.seedProgram.law scale uniformAtomMass hg
    uniformAtomMass_pos.le uniform_mass other hscale

/-- A maximum-atom contract also covers nonsparse sources. Choosing an atom
cap `2⁻ᵏ` expresses a min-entropy premise; the premise is supplied, not inferred
from the observed seed or an entropy-device name. -/
def atomCapCertificate (source : PMF UInt64) (cap : ℚ) (hc : 0 ≤ cap)
    (hmass : ∀ seed, source seed ≤ ENNReal.ofReal (cap : ℝ)) : Certificate source where
  scale := cap / uniformAtomMass
  slack := 0
  scale_nonneg := div_nonneg hc uniformAtomMass_pos.le
  slack_nonneg := le_refl _
  sound := by
    simp only [Rat.cast_zero, ENNReal.ofReal_zero]
    apply LawApproximation.of_pointwise
    intro seed
    have hg : 0 ≤ ((cap / uniformAtomMass : ℚ) : ℝ) := by
      exact_mod_cast div_nonneg hc uniformAtomMass_pos.le
    calc
      source seed ≤ ENNReal.ofReal (cap : ℝ) := hmass seed
      _ = ENNReal.ofReal ((cap / uniformAtomMass : ℚ) : ℝ) * SplitMix.seedProgram.law seed := by
        rw [uniform_mass, ← ENNReal.ofReal_mul hg, ← Rat.cast_mul,
          div_mul_cancel₀ _ (ne_of_gt uniformAtomMass_pos)]

theorem reference_bound (source : PMF UInt64) (certificate : Certificate source)
    (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → ℚ) (ε : ℚ) (hε : 0 < ε) :
    source.toOuterMeasure {seed |
      ε + FiniteMean.bias m hm data ≤
        |FiniteMean.reference n hnp m hm data seed - rationalPopulationMean data|} ≤
      ENNReal.ofReal (certificate.bound (FiniteMean.probabilityBound n m hm data ε) : ℝ) :=
  certificate.transfer _ _ (FiniteMean.probabilityBound_nonneg _ _ _ _ _)
    (FiniteMean.reference_bound n hn hnp m hm data ε hε)

theorem evaluate_bound (source : PMF UInt64) (certificate : Certificate source)
    (n : Nat) (hn : 0 < n) (hnp : n ≤ Seed64.prime) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (ε : ℚ) (hε : 0 < ε) :
    source.toOuterMeasure {seed |
      Numeric.Total.bad (rationalPopulationMean (fun i => (data i).rational))
        (ε + FiniteMean.bias m hm (fun i => (data i).rational)) (FiniteMean.evaluate n hnp m hm data seed)} ≤
      ENNReal.ofReal (certificate.bound
        (FiniteMean.probabilityBound n m hm (fun i => (data i).rational) ε) : ℝ) :=
  certificate.transfer _ _ (FiniteMean.probabilityBound_nonneg _ _ _ _ _)
    (FiniteMean.evaluate_bound n hn hnp m hm data ε hε)

end Stochastic.SeedLaw
