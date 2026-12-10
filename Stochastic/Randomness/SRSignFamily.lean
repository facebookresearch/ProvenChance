-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.SRSeed
public import Stochastic.Randomness.RademacherFamily

@[expose] public section

/-! Pairwise Rademacher signs of the actual scaled, one-word SR stream.
Coordinate scaling preserves the whole-word joint laws, so every injective
collection of active sites admits the same degree-two moment transfer. -/

namespace Stochastic.SRSignFamily

open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def bit (point : Fin BinaryGenerator.cardinal) (source : EntropyVector.Words 1) : Bool :=
  RademacherFamily.select (SRSeed.word source point).toFin

theorem measurable_bit (point : Fin BinaryGenerator.cardinal) : Measurable (bit point) := by
  exact (Measurable.of_discrete (f := fun coefficients : Fin 2 → Fin BinaryGenerator.cardinal =>
    RademacherFamily.select (SRSeed.scaled coefficients point).toFin)).comp
      (BinaryGenerator.measurable_wordEquiv 1)

theorem bit_law (point : Fin BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram 1).law.map (fun source => bit point source) = Program.coin.law := by
  have htuple := SRSeed.tuple_law (fun _ : Fin 1 => point)
    (fun _ _ _ => Subsingleton.elim _ _) (by decide : 1 ≤ 2)
  have h := congrArg (fun law : PMF (Fin 1 → Fin BinaryGenerator.cardinal) =>
    law.map (RademacherFamily.select ∘ fun values => values 0)) htuple
  rw [← PMF.map_comp,← PMF.map_comp,FinitePolynomial.seedProgram,
    RademacherFamily.iid_coordinate_law,RademacherFamily.select_uniform] at h
  simp only [PMF.map_comp,Function.comp_def] at h
  exact h

theorem bits_tuple_law {t : Nat} (points : Fin t → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (ht : t ≤ 2) :
    (EntropyVector.seedProgram 1).law.map (fun source i => bit (points i) source) =
      (Program.iid t Program.coin).law := by
  have h := congrArg (fun law : PMF (Fin t → Fin BinaryGenerator.cardinal) =>
    law.map (fun values i => RademacherFamily.select (values i)))
      (SRSeed.tuple_law points distinct ht)
  have hs :
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law.map
        (fun values i => RademacherFamily.select (values i)) = (Program.iid t Program.coin).law := by
    rw [FinitePolynomial.seedProgram,← Program.law_map,Program.iid_map]
    ext bits
    simp only [Program.law_iid_apply,Program.law_map,RademacherFamily.select_uniform]
  simpa only [PMF.map_comp,Function.comp_def,bit] using h.trans hs

noncomputable def sign (point : Fin BinaryGenerator.cardinal)
    (source : EntropyVector.Words 1) : ℝ := Rademacher.sign (bit point source)

theorem sign_measurable (point : Fin BinaryGenerator.cardinal) : Measurable (sign point) :=
  (Measurable.of_discrete (f := Rademacher.sign)).comp (measurable_bit point)

theorem sign_memLp (point : Fin BinaryGenerator.cardinal) (k : Nat) :
    MemLp (sign point) k (EntropyVector.seedProgram 1).law.toMeasure := by
  apply MemLp.of_bound (sign_measurable point).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun source => by
    simp [sign,Real.norm_eq_abs,Rademacher.sign_abs])

theorem sign_moment (point : Fin BinaryGenerator.cardinal) (j : Nat) :
    (∫ source, sign point source^j ∂(EntropyVector.seedProgram 1).law.toMeasure) =
      Program.coin.expect (fun b => Rademacher.sign b^j) := by
  apply RademacherFamily.integral_from_bitlaw _ (bit point) (measurable_bit point) _ j
  rw [PMF.toMeasure_map _ _ (measurable_bit point),bit_law]

theorem limited_independent {n : Nat} (points : Fin n → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) :
    LimitedIndependent 2 (fun i => sign (points i)) (EntropyVector.seedProgram 1).law.toMeasure := by
  intro t sites hinj ht
  let bits : Fin t → EntropyVector.Words 1 → Bool := fun i source => bit (points (sites i)) source
  have hb (i : Fin t) : Measurable (bits i) := measurable_bit (points (sites i))
  have htuple : (EntropyVector.seedProgram 1).law.toMeasure.map (fun source i => bits i source) =
      Measure.pi (fun _ : Fin t => Program.coin.law.toMeasure) := by
    rw [PMF.toMeasure_map _ _ (measurable_pi_iff.mpr hb)]
    change ((EntropyVector.seedProgram 1).law.map
      (fun source i => bit (points (sites i)) source)).toMeasure = _
    exact (congrArg PMF.toMeasure
      (bits_tuple_law (fun i => points (sites i)) (distinct.comp hinj) ht)).trans
        (Program.law_iid_toMeasure t Program.coin)
  have hm (i : Fin t) : (EntropyVector.seedProgram 1).law.toMeasure.map (bits i) =
      Program.coin.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (hb i)]
    exact congrArg PMF.toMeasure (bit_law (points (sites i)))
  have hi : iIndepFun bits (EntropyVector.seedProgram 1).law.toMeasure :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hb i).aemeasurable)).mpr
      (htuple.trans (congrArg Measure.pi (funext fun i => (hm i).symm)))
  exact hi.comp (fun _ => Rademacher.sign) (fun _ => Measurable.of_discrete)

theorem weighted_moment {n m : Nat} (points : Fin n → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (weights : Fin n → ℝ) (hm : m ≤ 2) :
    (∫ source, (∑ i : Fin n, weights i*sign (points i) source)^m
      ∂(EntropyVector.seedProgram 1).law.toMeasure) =
        (Program.iid n Program.coin).expect (fun bits => Rademacher.weightedSum weights bits^m) := by
  rw [Program.expect_eq_integral]
  exact MomentPolynomial.weighted_sum_power_transfer weights (limited_independent points distinct)
    (RademacherFamily.reference_independent n 2) hm (fun i => sign_memLp (points i) 2)
    (fun i => RademacherFamily.reference_memLp i 2)
    (fun i j _ => (sign_moment (points i) j).trans (RademacherFamily.reference_moment i j).symm)

theorem second_moment {n : Nat} (points : Fin n → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (weights : Fin n → ℝ) :
    (∫ source, (∑ i : Fin n, weights i*sign (points i) source)^2
      ∂(EntropyVector.seedProgram 1).law.toMeasure) = ∑ i : Fin n, weights i^2 := by
  rw [weighted_moment points distinct weights (by decide : 2 ≤ 2),Rademacher.second_moment]

end Stochastic.SRSignFamily
