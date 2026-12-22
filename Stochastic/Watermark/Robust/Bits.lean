-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.FiniteBernoulli
public import Stochastic.Randomness.BinaryMoments
@[expose] public section

namespace Stochastic.WatermarkRobust
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- One fair bit of the actual polynomial word. The bit is selected after
the collision-free registry identifier has been fixed. -/
def bit {W : Nat} (key : EntropyVector.Words W)
    (point : Fin BinaryGenerator.cardinal) : Bool :=
  RademacherFamily.select (BinaryGenerator.seededIndex key point)

@[fun_prop] theorem measurable_bit {W : Nat} (point : Fin BinaryGenerator.cardinal) :
    Measurable (fun key : EntropyVector.Words W => bit key point) :=
  (Measurable.of_discrete (f := RademacherFamily.select)).comp
    (BinaryGenerator.measurable_seededIndex point)

theorem iid_select_law (t : Nat) :
    (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law.map
      (fun words i => RademacherFamily.select (words i)) = (Program.iid t Program.coin).law := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (by fun_prop), FinitePolynomial.seedProgram,
    Program.law_iid_toMeasure]
  simp only [Program.law_uniform]
  rw [Measure.pi_map_pi (fun _ => (Measurable.of_discrete (f := RademacherFamily.select)).aemeasurable)]
  have marginal : (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).toMeasure.map
      RademacherFamily.select = Program.coin.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    simpa only [Program.law_uniform] using congrArg PMF.toMeasure RademacherFamily.select_uniform
  simp_rw [marginal]
  exact (Program.law_iid_toMeasure _ _).symm

theorem coefficient_bits_law (W : Nat) :
    (EntropyVector.seedProgram W).law.map
      (fun key i => RademacherFamily.select (BinaryGenerator.wordEquiv W key i)) =
        (Program.iid (W*2) Program.coin).law := by
  have law := congrArg (fun distribution : PMF (Fin (W*2) → Fin BinaryGenerator.cardinal) =>
    distribution.map (fun words i => RademacherFamily.select (words i)))
      (BinaryGenerator.coefficient_law W)
  rw [iid_select_law] at law
  simpa only [PMF.map_comp, Function.comp_def] using law

/-- Every selected tuple within the polynomial independence budget is an
actual IID fair-bit tuple. This is a consequence of the proved word codec. -/
theorem tuple_law {W t : Nat} (points : Fin t → Fin BinaryGenerator.cardinal)
    (distinct : Function.Injective points) (budget : t ≤ W*2)
    (field_budget : W*2 ≤ BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).law.map (fun key i => bit key (points i)) =
      (Program.iid t Program.coin).law := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (by fun_prop)]
  have compose : (fun key : EntropyVector.Words W => fun i => bit key (points i)) =
      (fun words : Fin t → Fin BinaryGenerator.cardinal => fun i => RademacherFamily.select (words i)) ∘
        (fun key : EntropyVector.Words W => fun i => BinaryGenerator.seededIndex key (points i)) := rfl
  rw [compose, ← Measure.map_map (by fun_prop) (BinaryGenerator.measurable_tuple points),
    BinaryGenerator.tuple_measure_law points distinct budget field_budget,
    Measure.pi_map_pi (fun _ => (Measurable.of_discrete (f := RademacherFamily.select)).aemeasurable)]
  have marginal : (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).toMeasure.map
      RademacherFamily.select = Program.coin.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    simpa only [Program.law_uniform] using congrArg PMF.toMeasure RademacherFamily.select_uniform
  simp_rw [marginal]
  exact (Program.law_iid_toMeasure _ _).symm

theorem bit_law {W : Nat} (positive : 0 < W)
    (field_budget : W*2 ≤ BinaryGenerator.cardinal) (point : Fin BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).law.map (fun key => bit key point) = Program.coin.law := by
  have law := tuple_law (fun _ : Fin 1 => point) (fun _ _ _ => Subsingleton.elim _ _)
    (by omega : 1 ≤ W*2) field_budget
  have observed := congrArg (fun distribution : PMF (Fin 1 → Bool) =>
    distribution.map (fun bits => bits 0)) law
  rw [Program.iid_coordinate_law] at observed
  simpa only [PMF.map_comp, Function.comp_def] using observed

theorem bit_mean {W : Nat} (positive : 0 < W)
    (field_budget : W*2 ≤ BinaryGenerator.cardinal) (point : Fin BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).expect (fun key => FiniteBernoulli.realValue (bit key point)) = 1/2 := by
  rw [Program.expect_eq_integral]
  have map : (EntropyVector.seedProgram W).law.toMeasure.map (fun key => bit key point) =
      Program.coin.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_bit point), bit_law positive field_budget]
  rw [← integral_map (measurable_bit point).aemeasurable
    (Measurable.of_discrete (f := FiniteBernoulli.realValue)).aestronglyMeasurable,
    map, ← Program.expect_eq_integral]
  norm_num [Rademacher.coin_expect, FiniteBernoulli.realValue]

theorem bits_pairwise {W N : Nat} (positive : 0 < W)
    (field_budget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points) :
    Pairwise (fun i j => IndepFun (fun key : EntropyVector.Words W => bit key (points i))
      (fun key => bit key (points j)) (EntropyVector.seedProgram W).law.toMeasure) := by
  intro i j different
  have words := (BinaryGenerator.limited_independent W field_budget).independent
    (by omega : 2 ≤ W*2) (points i) (points j) (fun same => different (distinct same))
  exact words.comp Measurable.of_discrete Measurable.of_discrete

/-- The null variance of the distinct registered-bit count is exactly N/4,
even when the document is much longer than the joint independence budget. -/
theorem null_second_moment {W N : Nat} (positive : 0 < W)
    (field_budget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points) :
    (EntropyVector.seedProgram W).expect (fun key =>
      FiniteBernoulli.centeredCount (fun i key => bit key (points i)) (1/2) key^2) = N/4 := by
  rw [FiniteBernoulli.second_moment (EntropyVector.seedProgram W)
    (fun i key => bit key (points i)) (fun i => measurable_bit (points i)) (1/2)
    (fun i => bit_mean positive field_budget (points i)) (bits_pairwise positive field_budget points distinct)]
  ring

end Stochastic.WatermarkRobust
