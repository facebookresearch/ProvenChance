-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.FieldSeeds
public import Stochastic.Randomness.Polynomial

@[expose] public section

/-! Whole-word seeds for even-order polynomial families. Each accepted word
supplies two field coefficients, low degree first. The codec is bijective on
accepted vectors, and the complete conditional coefficient law is uniform.
In particular two independent entropy words supply a four-wise family. -/

namespace Stochastic.PolynomialSeeds

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Coefficients (n : Nat) := Fin (n*2) → Fin Seed64.prime

def coefficientEquiv (n : Nat) : FieldSeeds.Seeds n ≃ Coefficients n where
  toFun seeds position :=
    let pair := finProdFinEquiv.symm position
    if pair.2 = 0 then (seeds pair.1).1 else (seeds pair.1).2
  invFun coefficients word :=
    (coefficients (finProdFinEquiv (word, 0)), coefficients (finProdFinEquiv (word, 1)))
  left_inv seeds := by
    funext word
    apply Prod.ext <;> simp
  right_inv coefficients := by
    funext position
    obtain ⟨⟨word, digit⟩, rfl⟩ := finProdFinEquiv.surjective position
    fin_cases digit <;> simp

theorem coefficient_law (n : Nat) :
    (Program.iid n (PairwiseGenerator.seedProgram (p := Seed64.prime))).law.map
      (coefficientEquiv n) = (PolynomialGenerator.seedProgram (p := Seed64.prime) (n*2)).law := by
  ext coefficients
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [Program.law_iid_apply, PairwiseGenerator.seed_mass, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, PolynomialGenerator.seed_mass]
  rw [← pow_two, ← pow_mul, Nat.mul_comm 2 n]

def decode {n : Nat} (words : EntropyVector.Words n) : Option (Coefficients n) :=
  (FieldSeeds.decode words).map (coefficientEquiv n)

theorem decode_some_iff {n : Nat} (words : EntropyVector.Words n)
    (coefficients : Coefficients n) : decode words = some coefficients ↔
      words = fun i => Seed64.digitsEquiv.symm
        (Seed64.embed (((coefficientEquiv n).symm coefficients) i)) := by
  constructor
  · intro h
    obtain ⟨seeds, hs, hc⟩ := Option.map_eq_some_iff.mp h
    have he : seeds = (coefficientEquiv n).symm coefficients :=
      (coefficientEquiv n).injective (hc.trans ((coefficientEquiv n).apply_symm_apply _).symm)
    subst seeds
    exact (FieldSeeds.decode_some_iff words _).mp hs
  · intro h
    have hs := (FieldSeeds.decode_some_iff words ((coefficientEquiv n).symm coefficients)).mpr h
    simp only [decode, hs, Option.map_some, Equiv.apply_symm_apply]

theorem decode_none_iff {n : Nat} (words : EntropyVector.Words n) :
    decode words = none ↔ FieldSeeds.decode words = none := by simp [decode]

def program (n : Nat) : Program (Option (Coefficients n)) :=
  (EntropyVector.seedProgram n).map decode

theorem some_mass (n : Nat) (coefficients : Coefficients n) :
    (program n).law (some coefficients) = ((UInt64.size : ENNReal)⁻¹)^n := by
  classical
  simp only [program, Program.law_map, PMF.map_apply,
    eq_comm (a := some coefficients), decode_some_iff, tsum_ite_eq, EntropyVector.seed_mass]

theorem failure_mass (n : Nat) : (program n).law none = 1-FieldSeeds.successMass n := by
  rw [← FieldSeeds.failure_mass]
  simp only [program, FieldSeeds.program, Program.law_map, PMF.map_apply,
    eq_comm (a := none), decode_none_iff]

theorem some_mass_scaled (n : Nat) (coefficients : Coefficients n) :
    (program n).law (some coefficients) = FieldSeeds.successMass n *
      (PolynomialGenerator.seedProgram (p := Seed64.prime) (n*2)).law coefficients := by
  have hmass := congrArg (fun law : PMF (Coefficients n) => law coefficients) (coefficient_law n)
  rw [PairwiseGenerator.map_equiv_apply] at hmass
  rw [some_mass, ← hmass]
  simpa only [FieldSeeds.some_mass] using
    FieldSeeds.some_mass_scaled n ((coefficientEquiv n).symm coefficients)

theorem conditional_success_law (n : Nat) (coefficients : Coefficients n) :
    (program n).law (some coefficients) / FieldSeeds.successMass n =
      (PolynomialGenerator.seedProgram (p := Seed64.prime) (n*2)).law coefficients := by
  rw [some_mass_scaled, mul_comm]
  exact ENNReal.mul_div_cancel_right (FieldSeeds.successMass_ne_zero n) (FieldSeeds.successMass_ne_top n)

theorem supported_event_le (n : Nat) (event : Coefficients n → Prop) :
    (EntropyVector.seedProgram n).law.toOuterMeasure {words | Seed64.supported event (decode words)} ≤
      (PolynomialGenerator.seedProgram (p := Seed64.prime) (n*2)).law.toOuterMeasure
        {coefficients | event coefficients} := by
  apply Seed64.transfer_supported (EntropyVector.seedProgram n).law (program n).law
    (PolynomialGenerator.seedProgram (p := Seed64.prime) (n*2)).law
    decode (Program.law_map _ _).symm
  intro coefficients
  rw [some_mass_scaled]
  simpa only [one_mul] using mul_le_mul_left (FieldSeeds.successMass_le_one n)
    ((PolynomialGenerator.seedProgram (p := Seed64.prime) (n*2)).law coefficients)

end Stochastic.PolynomialSeeds
