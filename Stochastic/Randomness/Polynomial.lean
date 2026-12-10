-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Pairwise
public import Stochastic.IID
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Embedding

@[expose] public section

/-!
# Executable polynomial counter families

A degree-below-`k` polynomial needs `k` independent uniform field digits.
Evaluating it at any `k` distinct counters has exactly the same joint law as
`k` fresh uniform digits. This is a seed-ensemble theorem: a fixed coefficient
vector defines a deterministic stream. No PRNG independence assumption is used.

The construction and its proof are the classical Vandermonde argument; the
library's contribution is the connection to its executable `Program` semantics.
-/

namespace Stochastic.PolynomialGenerator

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {p : Nat} [Fact p.Prime]

/-- Independent base-`p` coefficients, low degree first. -/
def seedProgram (k : Nat) : Program (Fin k → Fin p) :=
  Program.iid k (Program.uniform p (Nat.Prime.pos Fact.out))

@[simp] theorem seed_mass (k : Nat) (seed : Fin k → Fin p) :
    (seedProgram (p := p) k).law seed = ((p : ENNReal)⁻¹) ^ k := by
  simp [seedProgram, Program.law_iid_apply]

/-- The actual computable counter. All operations take place in the prime field. -/
def index {k : Nat} (seed : Fin k → Fin p) (counter : Fin p) : Fin p :=
  (ZMod.finEquiv p).symm
    (∑ j : Fin k, ZMod.finEquiv p (seed j) * (ZMod.finEquiv p counter) ^ j.val)

@[simp] theorem index_zero {k : Nat} (counter : Fin p) :
    index (0 : Fin k → Fin p) counter = 0 := by
  simp [index]

def tuple {k : Nat} (points : Fin k → Fin p) (seed : Fin k → Fin p) : Fin k → Fin p :=
  fun i => index seed (points i)

theorem tuple_injective {k : Nat} (points : Fin k → Fin p)
    (distinct : Function.Injective points) : Function.Injective (tuple points) := by
  intro left right h
  let e := ZMod.finEquiv p
  have hp : Function.Injective (fun i => e (points i)) := e.injective.comp distinct
  have hm : (Matrix.vandermonde (fun i => e (points i))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hp
  have he : (Matrix.vandermonde (fun i => e (points i))).mulVec (fun j => e (left j)) =
      (Matrix.vandermonde (fun i => e (points i))).mulVec (fun j => e (right j)) := by
    funext i
    have hi := congrArg (fun values : Fin k → Fin p => e (values i)) h
    simpa only [tuple, index, RingEquiv.apply_symm_apply, Matrix.mulVec, Matrix.vandermonde_apply,
      dotProduct, e, mul_comm] using hi
  have hc := Matrix.mulVec_injective_of_det_ne_zero hm he
  funext j
  exact e.injective (congrFun hc j)

/-- Used only in proofs; native evaluation calls the computable `index` directly. -/
noncomputable def tupleEquiv {k : Nat} (points : Fin k → Fin p)
    (distinct : Function.Injective points) : (Fin k → Fin p) ≃ (Fin k → Fin p) :=
  Equiv.ofBijective (tuple points)
    ((Fintype.bijective_iff_injective_and_card (tuple points)).mpr
      ⟨tuple_injective points distinct, rfl⟩)

/-- The entire selected tuple has the IID law, including all events on that tuple. -/
theorem tuple_law {k : Nat} (points : Fin k → Fin p)
    (distinct : Function.Injective points) :
    (seedProgram (p := p) k).law.map (tuple points) = (seedProgram (p := p) k).law := by
  ext result
  change ((seedProgram (p := p) k).law.map (tupleEquiv points distinct)) result = _
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [seed_mass]

/-- Deterministic observations of the selected counters inherit the joint IID law. -/
theorem observed_tuple_law {α : Type*} {k : Nat} (points : Fin k → Fin p)
    (distinct : Function.Injective points) (observe : Fin p → α) :
    (seedProgram (p := p) k).law.map (fun seed i => observe (index seed (points i))) =
      (seedProgram (p := p) k).law.map (fun values i => observe (values i)) := by
  have h := congrArg (fun law : PMF (Fin k → Fin p) =>
    law.map (fun values i => observe (values i))) (tuple_law points distinct)
  simpa only [PMF.map_comp, Function.comp_def, tuple] using h

/-- Restricting an IID coefficient vector to distinct coordinates gives the
corresponding shorter IID vector. -/
theorem uniform_projection_law {t k : Nat} (select : Fin t ↪ Fin k) :
    (seedProgram (p := p) k).law.map (fun values i => values (select i)) =
      (seedProgram (p := p) t).law := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (Measurable.of_discrete)]
  have hi : iIndepFun (fun (i : Fin t) (values : Fin k → Fin p) => values (select i))
      (seedProgram (p := p) k).law.toMeasure :=
    iIndepFun.precomp select.injective
      (Program.independent_iid k (Program.uniform p (Nat.Prime.pos Fact.out)))
  rw [hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply (select i)).aemeasurable)]
  simp only [seedProgram, Program.law_iid_toMeasure, Program.law_uniform]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin k =>
    (uniformLaw p (Nat.Prime.pos Fact.out)).toMeasure) (select i)).map_eq

omit [Fact p.Prime] in
/-- Extend a short distinct counter tuple without enumerating the field. The
extension is proof-only; the executable generator needs only the original tuple. -/
theorem extend_points {t k : Nat} (points : Fin t → Fin p)
    (distinct : Function.Injective points) (htk : t ≤ k) (hkp : k ≤ p) :
    ∃ extended : Fin k → Fin p, Function.Injective extended ∧
      ∀ i, extended (Fin.castLE htk i) = points i := by
  classical
  let embedding : Fin t ↪ Fin p := ⟨points, distinct⟩
  let Available := {x : Fin p // x ∉ Set.range embedding}
  have hrange : Fintype.card (Set.range embedding) = t := by
    rw [Fintype.card_range embedding, Fintype.card_fin]
  have havailable : Fintype.card Available = p - t := by
    change Fintype.card {x : Fin p // ¬x ∈ Set.range embedding} = _
    rw [Fintype.card_subtype_compl, hrange, Fintype.card_fin]
  obtain ⟨extra⟩ : Nonempty (Fin (k - t) ↪ Available) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, havailable]; omega)
  let fresh : Fin (k - t) → Fin p := fun i => (extra i).val
  have hfresh : Function.Injective fresh := Subtype.val_injective.comp extra.injective
  have hcross : ∀ i j, points i ≠ fresh j := by
    intro i j h
    exact (extra j).property ⟨i, h⟩
  have happ : Function.Injective (Fin.append points fresh) :=
    Fin.append_injective_iff.mpr ⟨distinct, hfresh, hcross⟩
  let extended : Fin k → Fin p :=
    fun i => Fin.append points fresh (Fin.cast (Nat.add_sub_of_le htk).symm i)
  refine ⟨extended, happ.comp (Fin.cast_injective _), ?_⟩
  intro i
  change Fin.append points fresh (Fin.cast (Nat.add_sub_of_le htk).symm (Fin.castLE htk i)) = _
  rw [show Fin.cast (Nat.add_sub_of_le htk).symm (Fin.castLE htk i) = Fin.castAdd (k - t) i
      from Fin.ext rfl]
  exact Fin.append_left _ _ _

/-- Every tuple of at most `k` distinct outputs has the joint IID law. The
horizon premise is essential: the field must contain `k` distinct counters. -/
theorem limited_tuple_law {t k : Nat} (points : Fin t → Fin p)
    (distinct : Function.Injective points) (htk : t ≤ k) (hkp : k ≤ p) :
    (seedProgram (p := p) k).law.map (fun seed i => index seed (points i)) =
      (seedProgram (p := p) t).law := by
  obtain ⟨extended, hinj, hagree⟩ := extend_points points distinct htk hkp
  have h := congrArg (fun law : PMF (Fin k → Fin p) =>
    law.map (fun values i => values (Fin.castLE htk i))) (tuple_law extended hinj)
  rw [PMF.map_comp] at h
  have hp := uniform_projection_law (p := p) (Fin.castLEEmb htk)
  change (seedProgram (p := p) k).law.map (fun values i => values (Fin.castLE htk i)) =
    (seedProgram (p := p) t).law at hp
  rw [hp] at h
  simpa only [Function.comp_def, tuple, hagree] using h

/-- Each counter has exactly the uniform field law. This is a consequence of
the proved tuple law, rather than a separate generator assumption. -/
theorem index_law {k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p) (point : Fin p) :
    (seedProgram (p := p) k).law.map (fun seed => index seed point) =
      uniformLaw p (Nat.Prime.pos Fact.out) := by
  have htuple := limited_tuple_law (fun _ : Fin 1 => point)
    (fun _ _ _ => Subsingleton.elim _ _) hk hkp
  have h := congrArg (fun law : PMF (Fin 1 → Fin p) =>
    law.map (fun values => values 0)) htuple
  simp only [PMF.map_comp, Function.comp_def] at h
  have hcoordinate : (seedProgram (p := p) 1).law.map (fun values => values 0) =
      uniformLaw p (Nat.Prime.pos Fact.out) := by
    simpa only [seedProgram, Program.law_uniform] using
      Program.iid_coordinate_law 1 (Program.uniform p (Nat.Prime.pos Fact.out)) (0 : Fin 1)
  rwa [hcoordinate] at h

/-- Measure-theoretic form of the exact selected-counter law, for direct use
with integration, conditional laws, and independence theorems. -/
theorem tuple_measure_law {t k : Nat} (points : Fin t → Fin p)
    (distinct : Function.Injective points) (htk : t ≤ k) (hkp : k ≤ p) :
    (seedProgram (p := p) k).law.toMeasure.map (fun seed i => index seed (points i)) =
      Measure.pi (fun _ : Fin t => (uniformLaw p (Nat.Prime.pos Fact.out)).toMeasure) := by
  rw [PMF.toMeasure_map _ _ (Measurable.of_discrete),
    limited_tuple_law points distinct htk hkp, seedProgram, Program.law_iid_toMeasure]
  simp only [Program.law_uniform]

/-- The actual selected counter functions are jointly independent. Arbitrary
coordinate-wise measurable observations may therefore use `iIndepFun.comp`. -/
theorem independent_tuple {t k : Nat} (points : Fin t → Fin p)
    (distinct : Function.Injective points) (htk : t ≤ k) (hkp : k ≤ p) :
    iIndepFun (fun i seed => index seed (points i)) (seedProgram (p := p) k).law.toMeasure := by
  have hmarginal (i : Fin t) :
      (seedProgram (p := p) k).law.toMeasure.map (fun seed => index seed (points i)) =
        (uniformLaw p (Nat.Prime.pos Fact.out)).toMeasure := by
    calc
      _ = ((seedProgram (p := p) k).law.toMeasure.map
          (fun seed j => index seed (points j))).map (fun values => values i) := by
        rw [Measure.map_map (measurable_pi_apply i) (Measurable.of_discrete)]
        rfl
      _ = _ := by
        rw [tuple_measure_law points distinct htk hkp]
        exact (measurePreserving_eval
          (fun _ : Fin t => (uniformLaw p (Nat.Prime.pos Fact.out)).toMeasure) i).map_eq
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun _ =>
    (Measurable.of_discrete).aemeasurable)).mpr
  rw [tuple_measure_law points distinct htk hkp]
  exact congrArg Measure.pi (funext (fun i => (hmarginal i).symm))

end Stochastic.PolynomialGenerator
