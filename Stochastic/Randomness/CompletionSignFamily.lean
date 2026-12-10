-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativeCompletion
public import Stochastic.Randomness.RademacherFamily

@[expose] public section

/-! Signs of the complete native XOR family. Every joint law below is
derived from `NativeCompletion.seeded_tuple_law`, including queries in
different blocks. No independence of the recursive rounding errors is used. -/

namespace Stochastic.CompletionSignFamily

open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def bit {B k n : Nat} (bound : B*(k+1) ≤ n*2) (site : Fin B × Fin (k+2))
    (source : EntropyVector.Words n) : Bool :=
  RademacherFamily.select (NativeCompletion.tuple bound (fun _ : Fin 1 => site) source 0)

theorem measurable_bit {B k n : Nat} (bound : B*(k+1) ≤ n*2) (site : Fin B × Fin (k+2)) :
    Measurable (bit bound site) := by
  exact (Measurable.of_discrete (f := fun coefficients : Fin (n*2) → Fin BinaryGenerator.cardinal =>
    RademacherFamily.select (NativeCompletion.observe (fun _ : Fin 1 => site)
      (fun i => coefficients (Fin.castLE bound i)) 0))).comp
        (BinaryGenerator.measurable_wordEquiv n)

theorem bits_tuple_law {B k n t : Nat} (bound : B*(k+1) ≤ n*2)
    (sites : Fin t → Fin B × Fin (k+2)) (distinct : Function.Injective sites) (ht : t ≤ k) :
    (EntropyVector.seedProgram n).law.map (fun source i => bit bound (sites i) source) =
      (Program.iid t Program.coin).law := by
  have h := congrArg (fun law : PMF (Fin t → Fin BinaryGenerator.cardinal) =>
    law.map (fun values i => RademacherFamily.select (values i)))
      (NativeCompletion.seeded_tuple_law bound sites ht distinct)
  have hs :
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law.map
        (fun values i => RademacherFamily.select (values i)) = (Program.iid t Program.coin).law := by
    rw [FinitePolynomial.seedProgram,← Program.law_map,Program.iid_map]
    ext bits
    simp only [Program.law_iid_apply,Program.law_map,RademacherFamily.select_uniform]
  simpa only [PMF.map_comp,Function.comp_def,bit,NativeCompletion.tuple,NativeCompletion.observe]
    using h.trans hs

theorem bit_law {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k)
    (site : Fin B × Fin (k+2)) :
    (EntropyVector.seedProgram n).law.map (fun source => bit bound site source) = Program.coin.law := by
  have h := congrArg (fun law : PMF (Fin 1 → Bool) => law.map (fun values => values 0))
    (bits_tuple_law bound (fun _ : Fin 1 => site) (fun _ _ _ => Subsingleton.elim _ _) hk)
  rw [PMF.map_comp,RademacherFamily.iid_coordinate_law] at h
  exact h

noncomputable def sign {B k n : Nat} (bound : B*(k+1) ≤ n*2) (site : Fin B × Fin (k+2))
    (source : EntropyVector.Words n) : ℝ := Rademacher.sign (bit bound site source)

theorem sign_measurable {B k n : Nat} (bound : B*(k+1) ≤ n*2) (site : Fin B × Fin (k+2)) :
    Measurable (sign bound site) :=
  (Measurable.of_discrete (f := Rademacher.sign)).comp (measurable_bit bound site)

theorem sign_memLp {B k n : Nat} (bound : B*(k+1) ≤ n*2) (site : Fin B × Fin (k+2)) (m : Nat) :
    MemLp (sign bound site) m (EntropyVector.seedProgram n).law.toMeasure := by
  apply MemLp.of_bound (sign_measurable bound site).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun source => by
    simp [sign,Real.norm_eq_abs,Rademacher.sign_abs])

theorem sign_moment {B k n : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k)
    (site : Fin B × Fin (k+2)) (j : Nat) :
    (∫ source, sign bound site source^j ∂(EntropyVector.seedProgram n).law.toMeasure) =
      Program.coin.expect (fun value => Rademacher.sign value^j) := by
  apply RademacherFamily.integral_from_bitlaw _ (bit bound site) (measurable_bit bound site) _ j
  rw [PMF.toMeasure_map _ _ (measurable_bit bound site),bit_law bound hk site]

theorem limited_independent {B k n N : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k)
    (points : Fin N → Fin B × Fin (k+2)) (distinct : Function.Injective points) :
    LimitedIndependent k (fun i => sign bound (points i)) (EntropyVector.seedProgram n).law.toMeasure := by
  intro t sites hinj ht
  let bits : Fin t → EntropyVector.Words n → Bool := fun i source => bit bound (points (sites i)) source
  have hb (i : Fin t) : Measurable (bits i) := measurable_bit bound (points (sites i))
  have htuple : (EntropyVector.seedProgram n).law.toMeasure.map (fun source i => bits i source) =
      Measure.pi (fun _ : Fin t => Program.coin.law.toMeasure) := by
    rw [PMF.toMeasure_map _ _ (measurable_pi_iff.mpr hb)]
    change ((EntropyVector.seedProgram n).law.map
      (fun source i => bit bound (points (sites i)) source)).toMeasure = _
    exact (congrArg PMF.toMeasure
      (bits_tuple_law bound (fun i => points (sites i)) (distinct.comp hinj) ht)).trans
        (Program.law_iid_toMeasure t Program.coin)
  have hm (i : Fin t) : (EntropyVector.seedProgram n).law.toMeasure.map (bits i) =
      Program.coin.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (hb i)]
    exact congrArg PMF.toMeasure (bit_law bound hk (points (sites i)))
  have hi : iIndepFun bits (EntropyVector.seedProgram n).law.toMeasure :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hb i).aemeasurable)).mpr
      (htuple.trans (congrArg Measure.pi (funext fun i => (hm i).symm)))
  exact hi.comp (fun _ => Rademacher.sign) (fun _ => Measurable.of_discrete)

theorem weighted_moment {B k n N m : Nat} (bound : B*(k+1) ≤ n*2) (hk : 0 < k)
    (points : Fin N → Fin B × Fin (k+2)) (distinct : Function.Injective points)
    (weights : Fin N → ℝ) (hm : m ≤ k) :
    (∫ source, (∑ i : Fin N, weights i*sign bound (points i) source)^m
      ∂(EntropyVector.seedProgram n).law.toMeasure) =
        (Program.iid N Program.coin).expect (fun bits => Rademacher.weightedSum weights bits^m) := by
  rw [Program.expect_eq_integral]
  exact MomentPolynomial.weighted_sum_power_transfer weights (limited_independent bound hk points distinct)
    (RademacherFamily.reference_independent N k) hm (fun i => sign_memLp bound (points i) k)
    (fun i => RademacherFamily.reference_memLp i k)
    (fun i j _ => (sign_moment bound hk (points i) j).trans (RademacherFamily.reference_moment i j).symm)

theorem second_moment {B k n N : Nat} (bound : B*(k+1) ≤ n*2) (hk : 2 ≤ k)
    (points : Fin N → Fin B × Fin (k+2)) (distinct : Function.Injective points) (weights : Fin N → ℝ) :
    (∫ source, (∑ i : Fin N, weights i*sign bound (points i) source)^2
      ∂(EntropyVector.seedProgram n).law.toMeasure) = ∑ i : Fin N, weights i^2 := by
  rw [weighted_moment bound (by omega) points distinct weights hk,Rademacher.second_moment]

end Stochastic.CompletionSignFamily
