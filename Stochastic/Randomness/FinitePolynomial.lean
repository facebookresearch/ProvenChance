-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Polynomial
public import Stochastic.Randomness.LimitedMoments

@[expose] public section

/-! Polynomial counters over any finite field, with an explicit finite
encoding. The same Vandermonde proof applies to prime and binary extension
fields. Probability statements stay on the encoded finite types. -/

namespace Stochastic.FinitePolynomial

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {F : Type*} [Field F] {q : Nat}

def seedProgram (q : Nat) (hq : 0 < q) (k : Nat) : Program (Fin k → Fin q) :=
  Program.iid k (Program.uniform q hq)

@[simp] theorem seed_mass (hq : 0 < q) (k : Nat) (seed : Fin k → Fin q) :
    (seedProgram q hq k).law seed = ((q : ENNReal)⁻¹)^k := by
  simp only [seedProgram, Program.law_iid_apply, Program.law_uniform,
    uniformLaw_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def index (encoding : Fin q ≃ F) {k : Nat} (seed : Fin k → Fin q) (counter : Fin q) : Fin q :=
  encoding.symm (∑ i : Fin k, encoding (seed i) * encoding counter ^ i.val)

def tuple (encoding : Fin q ≃ F) {k : Nat} (points : Fin k → Fin q)
    (seed : Fin k → Fin q) : Fin k → Fin q := fun i => index encoding seed (points i)

theorem tuple_injective (encoding : Fin q ≃ F) {k : Nat} (points : Fin k → Fin q)
    (distinct : Function.Injective points) : Function.Injective (tuple encoding points) := by
  intro left right h
  have hm : (Matrix.vandermonde (fun i => encoding (points i))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (encoding.injective.comp distinct)
  have he : (Matrix.vandermonde (fun i => encoding (points i))).mulVec (fun j => encoding (left j)) =
      (Matrix.vandermonde (fun i => encoding (points i))).mulVec (fun j => encoding (right j)) := by
    funext i
    have hi := congrArg (fun values : Fin k → Fin q => encoding (values i)) h
    simpa only [tuple, index, Equiv.apply_symm_apply, Matrix.mulVec, Matrix.vandermonde_apply,
      dotProduct, mul_comm] using hi
  have hc := Matrix.mulVec_injective_of_det_ne_zero hm he
  funext j
  exact encoding.injective (congrFun hc j)

noncomputable def tupleEquiv (encoding : Fin q ≃ F) {k : Nat} (points : Fin k → Fin q)
    (distinct : Function.Injective points) : (Fin k → Fin q) ≃ (Fin k → Fin q) :=
  Equiv.ofBijective (tuple encoding points)
    ((Fintype.bijective_iff_injective_and_card (tuple encoding points)).mpr
      ⟨tuple_injective encoding points distinct, rfl⟩)

theorem tuple_law (encoding : Fin q ≃ F) (hq : 0 < q) {k : Nat} (points : Fin k → Fin q)
    (distinct : Function.Injective points) :
    (seedProgram q hq k).law.map (tuple encoding points) = (seedProgram q hq k).law := by
  ext result
  change ((seedProgram q hq k).law.map (tupleEquiv encoding points distinct)) result = _
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [seed_mass]

theorem uniform_projection_law (hq : 0 < q) {t k : Nat} (select : Fin t ↪ Fin k) :
    (seedProgram q hq k).law.map (fun values i => values (select i)) = (seedProgram q hq t).law := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (Measurable.of_discrete)]
  have hi : iIndepFun (fun (i : Fin t) (values : Fin k → Fin q) => values (select i))
      (seedProgram q hq k).law.toMeasure :=
    iIndepFun.precomp select.injective (Program.independent_iid k (Program.uniform q hq))
  rw [hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply (select i)).aemeasurable)]
  simp only [seedProgram, Program.law_iid_toMeasure, Program.law_uniform]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin k => (uniformLaw q hq).toMeasure) (select i)).map_eq

theorem limited_tuple_law (encoding : Fin q ≃ F) (hq : 0 < q) {t k : Nat}
    (points : Fin t → Fin q) (distinct : Function.Injective points) (htk : t ≤ k) (hkq : k ≤ q) :
    (seedProgram q hq k).law.map (fun seed i => index encoding seed (points i)) =
      (seedProgram q hq t).law := by
  obtain ⟨extended, hinj, hagree⟩ := PolynomialGenerator.extend_points points distinct htk hkq
  have h := congrArg (fun law : PMF (Fin k → Fin q) =>
    law.map (fun values i => values (Fin.castLE htk i))) (tuple_law encoding hq extended hinj)
  rw [PMF.map_comp] at h
  have hp := uniform_projection_law hq (Fin.castLEEmb htk)
  change (seedProgram q hq k).law.map (fun values i => values (Fin.castLE htk i)) =
    (seedProgram q hq t).law at hp
  rw [hp] at h
  simpa only [Function.comp_def, tuple, hagree] using h

theorem observed_tuple_law (encoding : Fin q ≃ F) (hq : 0 < q) {α : Type*} {t k : Nat}
    (points : Fin t → Fin q) (distinct : Function.Injective points) (htk : t ≤ k) (hkq : k ≤ q)
    (observe : Fin q → α) :
    (seedProgram q hq k).law.map (fun seed i => observe (index encoding seed (points i))) =
      (seedProgram q hq t).law.map (fun values i => observe (values i)) := by
  have h := congrArg (fun law : PMF (Fin t → Fin q) =>
    law.map (fun values i => observe (values i))) (limited_tuple_law encoding hq points distinct htk hkq)
  simpa only [PMF.map_comp, Function.comp_def] using h

theorem tuple_measure_law (encoding : Fin q ≃ F) (hq : 0 < q) {t k : Nat}
    (points : Fin t → Fin q) (distinct : Function.Injective points) (htk : t ≤ k) (hkq : k ≤ q) :
    (seedProgram q hq k).law.toMeasure.map (fun seed i => index encoding seed (points i)) =
      Measure.pi (fun _ : Fin t => (uniformLaw q hq).toMeasure) := by
  rw [PMF.toMeasure_map _ _ (Measurable.of_discrete), limited_tuple_law encoding hq points distinct htk hkq,
    seedProgram, Program.law_iid_toMeasure]
  simp only [Program.law_uniform]

theorem independent_tuple (encoding : Fin q ≃ F) (hq : 0 < q) {t k : Nat}
    (points : Fin t → Fin q) (distinct : Function.Injective points) (htk : t ≤ k) (hkq : k ≤ q) :
    iIndepFun (fun i seed => index encoding seed (points i)) (seedProgram q hq k).law.toMeasure := by
  have hmarginal (i : Fin t) :
      (seedProgram q hq k).law.toMeasure.map (fun seed => index encoding seed (points i)) =
        (uniformLaw q hq).toMeasure := by
    calc
      _ = ((seedProgram q hq k).law.toMeasure.map
          (fun seed j => index encoding seed (points j))).map (fun values => values i) := by
        rw [Measure.map_map (measurable_pi_apply i) (Measurable.of_discrete)]
        rfl
      _ = _ := by
        rw [tuple_measure_law encoding hq points distinct htk hkq]
        exact (measurePreserving_eval (fun _ : Fin t => (uniformLaw q hq).toMeasure) i).map_eq
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun _ => (Measurable.of_discrete).aemeasurable)).mpr
  rw [tuple_measure_law encoding hq points distinct htk hkq]
  exact congrArg Measure.pi (funext fun i => (hmarginal i).symm)

theorem limited_independent (encoding : Fin q ≃ F) (hq : 0 < q) (k : Nat) (hk : k ≤ q) :
    LimitedIndependent k (fun i : Fin q => fun seed : Fin k → Fin q => index encoding seed i)
      (seedProgram q hq k).law.toMeasure := by
  intro t sites hinj ht
  exact independent_tuple encoding hq sites hinj ht hk

end Stochastic.FinitePolynomial
