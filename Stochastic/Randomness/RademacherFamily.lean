-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryGenerator
public import Stochastic.Randomness.BitSequence
public import Stochastic.Statistics.LinearMoments
public import Stochastic.Statistics.RademacherMoments

@[expose] public section

/-! Four-wise Rademacher signs produced by the executed binary field
counter. The bit marginal, source tuple law, integrability and reference
moment transfer are all derived for the actual two-word codec. -/

namespace Stochastic.RademacherFamily

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def select (index : Fin BinaryGenerator.cardinal) : Bool :=
  (BitVec.ofFin index).getLsbD 0

theorem select_uniform :
    (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.map select =
      Program.coin.law := by
  have h := congrArg (fun law : PMF (Fin 32 → Bool) => law.map (fun bits => bits 0))
    (EntropyBits.uniformBits_law 32)
  rw [EntropyBits.coordinate_law] at h
  simp only [PMF.map_comp, Function.comp_def] at h
  with_unfolding_all exact h

theorem iid_coordinate_law {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : Nat} (p : Program α) (i : Fin n) :
    (Program.iid n p).law.map (fun values => values i) = p.law := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (measurable_pi_apply i), Program.law_iid_toMeasure]
  exact (measurePreserving_eval (fun _ : Fin n => p.law.toMeasure) i).map_eq

def bit (point : Fin BinaryGenerator.cardinal) (source : EntropyVector.Words 2) : Bool :=
  select (BinaryGenerator.seededIndex source point)

theorem measurable_bit (point : Fin BinaryGenerator.cardinal) : Measurable (bit point) :=
  (Measurable.of_discrete (f := select)).comp (BinaryGenerator.measurable_seededIndex point)

theorem bit_law (point : Fin BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram 2).law.map (bit point) = Program.coin.law := by
  have htuple := BinaryGenerator.tuple_law (fun _ : Fin 1 => point)
    (fun _ _ _ => Subsingleton.elim _ _) (by decide : 1 ≤ 2*2)
    (by decide : 2*2 ≤ BinaryGenerator.cardinal)
  have h := congrArg (fun law : PMF (Fin 1 → Fin BinaryGenerator.cardinal) =>
    law.map (select ∘ fun values => values 0)) htuple
  rw [← PMF.map_comp, ← PMF.map_comp, FinitePolynomial.seedProgram, iid_coordinate_law, select_uniform] at h
  simp only [PMF.map_comp, Function.comp_def] at h
  with_unfolding_all exact h

noncomputable def sign (point : Fin BinaryGenerator.cardinal) (source : EntropyVector.Words 2) : ℝ :=
  Rademacher.sign (bit point source)

theorem sign_measurable (point : Fin BinaryGenerator.cardinal) : Measurable (sign point) :=
  (Measurable.of_discrete (f := Rademacher.sign)).comp (measurable_bit point)

theorem sign_memLp (point : Fin BinaryGenerator.cardinal) (k : Nat) :
    MemLp (sign point) k (EntropyVector.seedProgram 2).law.toMeasure := by
  apply MemLp.of_bound (sign_measurable point).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun source => by simp [sign, Real.norm_eq_abs, Rademacher.sign_abs])

theorem integral_from_bitlaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (bits : Ω → Bool) (hbits : Measurable bits) (hmap : P.map bits = Program.coin.law.toMeasure)
    (j : Nat) :
    (∫ omega, Rademacher.sign (bits omega)^j ∂P) =
      Program.coin.expect (fun b => Rademacher.sign b^j) := by
  rw [Program.expect_eq_integral, ← hmap]
  exact (integral_map hbits.aemeasurable
    (Measurable.of_discrete (f := fun b => Rademacher.sign b^j)).aestronglyMeasurable).symm

theorem sign_moment (point : Fin BinaryGenerator.cardinal) (j : Nat) :
    (∫ source, sign point source^j ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      Program.coin.expect (fun b => Rademacher.sign b^j) := by
  apply integral_from_bitlaw _ (bit point) (measurable_bit point) _ j
  rw [PMF.toMeasure_map _ _ (measurable_bit point), bit_law]

noncomputable def signs {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (i : Fin n)
    (source : EntropyVector.Words 2) : ℝ := sign (Fin.castLE hn i) source

theorem limited_independent {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) :
    LimitedIndependent 4 (signs hn) (EntropyVector.seedProgram 2).law.toMeasure := by
  intro t sites hinj ht
  have h := BinaryGenerator.independent_tuple (fun i => Fin.castLE hn (sites i))
    ((Fin.castLE_injective hn).comp hinj) ht (by decide : 2*2 ≤ BinaryGenerator.cardinal)
  exact h.comp (fun _ => fun index => Rademacher.sign (select index))
    (fun _ => Measurable.of_discrete)

noncomputable def referenceSigns {n : Nat} (i : Fin n) (bits : Fin n → Bool) : ℝ := Rademacher.sign (bits i)

theorem reference_independent (n k : Nat) :
    LimitedIndependent k (referenceSigns (n := n)) (Program.iid n Program.coin).law.toMeasure := by
  intro t sites hinj _
  exact (Program.independent_iid_map n Program.coin Rademacher.sign (Measurable.of_discrete)).precomp hinj

theorem reference_memLp {n : Nat} (i : Fin n) (k : Nat) :
    MemLp (referenceSigns i) k (Program.iid n Program.coin).law.toMeasure := by
  have hm : Measurable (referenceSigns i) :=
    (Measurable.of_discrete (f := Rademacher.sign)).comp (measurable_pi_apply i)
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun bits => by simp [referenceSigns, Real.norm_eq_abs, Rademacher.sign_abs])

theorem reference_moment {n : Nat} (i : Fin n) (j : Nat) :
    (∫ bits, referenceSigns i bits^j ∂(Program.iid n Program.coin).law.toMeasure) =
      Program.coin.expect (fun b => Rademacher.sign b^j) := by
  unfold referenceSigns
  apply integral_from_bitlaw _ (fun bits : Fin n → Bool => bits i) (measurable_pi_apply i) _ j
  rw [PMF.toMeasure_map _ _ (measurable_pi_apply i), iid_coordinate_law]

theorem weighted_moment {n m : Nat} (hn : n ≤ BinaryGenerator.cardinal) (weights : Fin n → ℝ)
    (hm : m ≤ 4) :
    (∫ source, (∑ i : Fin n, weights i*signs hn i source)^m ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      (Program.iid n Program.coin).expect (fun bits => Rademacher.weightedSum weights bits^m) := by
  rw [Program.expect_eq_integral]
  exact MomentPolynomial.weighted_sum_power_transfer weights (limited_independent hn)
    (reference_independent n 4) hm (fun i => sign_memLp (Fin.castLE hn i) 4)
    (fun i => reference_memLp i 4)
    (fun i j _ => (sign_moment (Fin.castLE hn i) j).trans (reference_moment i j).symm)

theorem second_moment {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (weights : Fin n → ℝ) :
    (∫ source, (∑ i : Fin n, weights i*signs hn i source)^2 ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      ∑ i : Fin n, weights i^2 := by
  rw [weighted_moment hn weights (by decide : 2 ≤ 4), Rademacher.second_moment]

theorem fourth_moment {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (weights : Fin n → ℝ) :
    (∫ source, (∑ i : Fin n, weights i*signs hn i source)^4 ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      3*(∑ i : Fin n, weights i^2)^2-2*∑ i : Fin n, weights i^4 := by
  rw [weighted_moment hn weights (by decide : 4 ≤ 4), Rademacher.fourth_moment]

end Stochastic.RademacherFamily
