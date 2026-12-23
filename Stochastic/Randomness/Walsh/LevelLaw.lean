-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.Walsh.Level
public import Stochastic.Randomness.RademacherThree
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

namespace Stochastic.WalshLevel
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- The level is executed from `k+m` fair bits. The signs are fresh across
blocks; the common shifted Walsh seed is deliberately reused. -/
def seedProgram (k m : Nat) : Program (Seed k m) :=
  (EntropyBits.bitProgram k).pair (EntropyBits.bitProgram m)

theorem seed_mass (k m : Nat) (seed : Seed k m) :
    (seedProgram k m).law seed = ((2 : ℝ≥0∞)⁻¹)^(k+m) := by
  rcases seed with ⟨u, bits⟩
  rw [seedProgram, Program.law_pair_apply, EntropyBits.bit_mass, EntropyBits.bit_mass, pow_add]

theorem measure_mass (k m : Nat) (seed : Seed k m) :
    (seedProgram k m).law.toMeasure.real {seed} = ((2 : ℝ)⁻¹)^(k+m) := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ seed (measurableSet_singleton seed),
    seed_mass, ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

theorem expect_sum {k m : Nat} (f : Seed k m → ℝ) :
    (seedProgram k m).expect f = ((2 : ℝ)⁻¹)^(k+m) * ∑ seed, f seed := by
  rw [Program.expect_eq_integral, integral_fintype (Program.integrable_law _ _)]
  simp_rw [measure_mass, smul_eq_mul]
  rw [← Finset.mul_sum]

noncomputable def realValue {k m : Nat} (offset : Fin m → WalshBlock.Bits k)
    (site : Site k m) (seed : Seed k m) : ℝ := value offset site seed

theorem moments {k m : Nat} (offset : Fin m → WalshBlock.Bits k) :
    RademacherThree.Moments (seedProgram k m) (realValue offset) where
  unit site seed := by
    change (value offset site seed : ℝ) * (value offset site seed : ℝ) = 1
    exact_mod_cast value_square offset site seed
  mean site := by
    have cancellation : (∑ seed : Seed k m, realValue offset site seed) = 0 := by
      change (∑ seed : Seed k m, (value offset site seed : ℝ)) = 0
      exact_mod_cast sum_value offset site
    rw [expect_sum, cancellation, mul_zero]
  pair a b different := by
    have cancellation :
        (∑ seed : Seed k m, realValue offset a seed * realValue offset b seed) = 0 := by
      change (∑ seed : Seed k m, (value offset a seed : ℝ) * (value offset b seed : ℝ)) = 0
      exact_mod_cast sum_pair offset a b different
    rw [expect_sum, cancellation, mul_zero]
  triple a b c := by
    have cancellation : (∑ seed : Seed k m,
        realValue offset a seed * realValue offset b seed * realValue offset c seed) = 0 := by
      change (∑ seed : Seed k m,
        (value offset a seed : ℝ) * (value offset b seed : ℝ) * (value offset c seed : ℝ)) = 0
      exact_mod_cast sum_triple offset a b c
    rw [expect_sum, cancellation, mul_zero]

/-- Reuse of the common shifted seed still gives the full three-wise law,
including arbitrary distinct addresses from different blocks. -/
theorem limited_independent {k m : Nat} (offset : Fin m → WalshBlock.Bits k) :
    LimitedIndependent 3 (realValue offset) (seedProgram k m).law.toMeasure :=
  RademacherThree.limited_real _ _ (moments offset)

def outputBit {k m : Nat} (offset : Fin m → WalshBlock.Bits k)
    (site : Site k m) (seed : Seed k m) : Bool := decide (value offset site seed = -1)

theorem output_eq {k m : Nat} (offset : Fin m → WalshBlock.Bits k)
    (site : Site k m) (seed : Seed k m) :
    RademacherThree.output (realValue offset) site seed = outputBit offset site seed := by
  rcases mul_self_eq_one_iff.mp (value_square offset site seed) with positive | negative
  · norm_num [RademacherThree.output, realValue, outputBit, positive]
  · norm_num [RademacherThree.output, realValue, outputBit, negative]

theorem tuple_law {k m t : Nat} (offset : Fin m → WalshBlock.Bits k)
    (sites : Fin t → Site k m) (distinct : Function.Injective sites) (budget : t ≤ 3) :
    (seedProgram k m).law.map (fun seed i => outputBit offset (sites i) seed) =
      (EntropyBits.bitProgram t).law := by
  have functions : (fun seed i => outputBit offset (sites i) seed) =
      (fun seed i => RademacherThree.output (realValue offset) (sites i) seed) := by
    funext seed i
    exact (output_eq offset (sites i) seed).symm
  rw [functions]
  exact RademacherThree.tuple_law _ _ (moments offset) sites distinct budget

/-- A computable injective address table, with no supplied distinctness
certificate beyond the necessary cardinality bound. -/
def bitEncoding (k : Nat) : WalshBlock.Bits k ≃ Fin (2^k) :=
  (EntropyBits.bitEquiv k).symm.trans BitVec.equivFin.toEquiv

def offsets {k m : Nat} (bound : m ≤ 2^k) (r : Fin m) : WalshBlock.Bits k :=
  (bitEncoding k).symm (Fin.castLE bound r)

theorem offsets_injective {k m : Nat} (bound : m ≤ 2^k) :
    Function.Injective (offsets bound) :=
  (bitEncoding k).symm.injective.comp (Fin.castLE_injective bound)

theorem spike_probability {k m : Nat} (offset : Fin m → WalshBlock.Bits k)
    (distinct : Function.Injective offset) :
    (seedProgram k m).expect (fun seed =>
      if (∃ r, seed.1 = offset r) then (1 : ℝ) else 0) = (m : ℝ) / (2 : ℝ)^k := by
  classical
  have counted (u : WalshBlock.Bits k) :
      (if (∃ r, u = offset r) then (1 : ℝ) else 0) =
        ∑ r : Fin m, if u = offset r then (1 : ℝ) else 0 := by
    by_cases active : ∃ r, u = offset r
    · obtain ⟨r, accepted⟩ := active
      rw [ite_eq_left ⟨r, accepted⟩]
      symm
      rw [Finset.sum_eq_single r (fun s _ different => by
        have absent : u ≠ offset s := by
          intro equal
          exact different (distinct (equal.symm.trans accepted))
        rw [ite_eq_right absent]) (by simp), ite_eq_left accepted]
    · rw [ite_eq_right active]
      symm
      apply Finset.sum_eq_zero
      intro r _
      exact ite_eq_right (fun equal => active ⟨r, equal⟩)
  have full : (∑ seed : Seed k m,
      if (∃ r, seed.1 = offset r) then (1 : ℝ) else 0) = (2 : ℝ)^m * m := by
    have inner (u : WalshBlock.Bits k) :
        (∑ bits : Fin m → Bool, if (∃ r, (u, bits).1 = offset r) then (1 : ℝ) else 0) =
          (2 : ℝ)^m * (if (∃ r, u = offset r) then (1 : ℝ) else 0) := by
      change (∑ _bits : Fin m → Bool, if (∃ r, u = offset r) then (1 : ℝ) else 0) = _
      simp
    rw [Fintype.sum_prod_type]
    simp_rw [inner]
    rw [← Finset.mul_sum]
    simp_rw [counted]
    rw [Finset.sum_comm]
    simp
  rw [expect_sum, full, pow_add]
  simp only [inv_pow]
  field_simp

theorem seed_card (k m : Nat) : Fintype.card (Seed k m) = 2^(k+m) := by
  simp [Seed, WalshBlock.Bits, pow_add]

theorem output_card (k m : Nat) : Fintype.card (Site k m) = m * 2^k := by
  simp [Site, WalshBlock.Bits]

end Stochastic.WalshLevel
