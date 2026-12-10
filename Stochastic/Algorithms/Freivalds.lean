-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.FieldSeeds
public import Stochastic.Notation
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Executable Freivalds verification over a prime field

The checker computes `A (B r)` and `C r`, using three matrix-vector products
and no matrix-matrix product. Correct products always pass. An incorrect
product passes with probability at most `1/p` under the proved joint seed law.
The contract is equality in `ZMod p`; integer equality needs an additional
bound excluding modular aliasing.

Freivalds' algorithm and its bound are established mathematics. This module
connects the actual finite program to fresh machine-word seeds with explicit
rejection and no claimed PRNG independence.
-/

namespace Stochastic.Freivalds

open MeasureTheory
open scoped BigOperators ENNReal Matrix

variable {p n : Nat} [Fact p.Prime]

abbrev MatrixN (p n : Nat) := Matrix (Fin n) (Fin n) (ZMod p)

/-- Keep the intermediate vector as an array in this fully applied function.
Lean's compiler can eta-expand a function-returning cache and thereby compute
its array again at each lookup. The explicit arrays here avoid that behavior. -/
def check (A B C : MatrixN p n) (vector : Fin n → ZMod p) : Bool :=
  let intermediate := Array.ofFn (B *ᵥ vector)
  let cached := fun i : Fin n => intermediate[i.val]'(by simp [intermediate])
  let left := Array.ofFn (A *ᵥ cached)
  let right := Array.ofFn (C *ᵥ vector)
  decide (left = right)

omit [Fact p.Prime] in
theorem check_eq (A B C : MatrixN p n) (vector : Fin n → ZMod p) :
    check A B C vector = decide (A *ᵥ (B *ᵥ vector) = C *ᵥ vector) := by
  have hinj (f g : Fin n → ZMod p) : Array.ofFn f = Array.ofFn g ↔ f = g := by
    constructor
    · intro h
      funext i
      have hi := congrArg (fun array : Array (ZMod p) => array[i.val]?) h
      simpa using hi
    · rintro rfl
      rfl
  simp only [check, Array.getElem_ofFn]
  change decide (Array.ofFn (A *ᵥ (B *ᵥ vector)) = Array.ofFn (C *ᵥ vector)) = _
  simp only [hinj]

theorem check_complete (A B C : MatrixN p n) (h : A * B = C) (vector : Fin n → ZMod p) :
    check A B C vector = true := by
  rw [check_eq, Matrix.mulVec_mulVec, h]
  simp

def vectorEquiv (p n : Nat) [Fact p.Prime] : (Fin n → Fin p) ≃ (Fin n → ZMod p) :=
  Equiv.piCongrRight (fun _ => (ZMod.finEquiv p).toEquiv)

def vectorProgram (p n : Nat) [Fact p.Prime] : Program (Fin n → ZMod p) :=
  (Program.iid n (Program.uniform p (Nat.Prime.pos Fact.out))).map (vectorEquiv p n)

theorem vector_mass (vector : Fin n → ZMod p) :
    (vectorProgram p n).law vector = ((p : ENNReal)⁻¹) ^ n := by
  rw [vectorProgram, Program.law_map, PairwiseGenerator.map_equiv_apply]
  simp only [Program.law_iid_apply, Program.law_uniform, uniformLaw_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem vector_law_equiv (e : (Fin n → ZMod p) ≃ (Fin n → ZMod p)) :
    (vectorProgram p n).law.map e = (vectorProgram p n).law := by
  ext vector
  rw [PairwiseGenerator.map_equiv_apply, vector_mass, vector_mass]

def rest (coeff : Fin n → ZMod p) (j : Fin n) (vector : Fin n → ZMod p) : ZMod p :=
  ∑ i ∈ Finset.univ.erase j, coeff i * vector i

theorem total_eq (coeff : Fin n → ZMod p) (j : Fin n) (vector : Fin n → ZMod p) :
    (∑ i, coeff i * vector i) = coeff j * vector j + rest coeff j vector := by
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm

theorem rest_update (coeff : Fin n → ZMod p) (j : Fin n) (vector : Fin n → ZMod p)
    (value : ZMod p) : rest coeff j (Function.update vector j value) = rest coeff j vector := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- Replace one coordinate by a nonzero linear functional. This is a
bijection, so a uniformly seeded vector retains its exact law. -/
def pivotEquiv (coeff : Fin n → ZMod p) (j : Fin n) (hj : coeff j ≠ 0) :
    (Fin n → ZMod p) ≃ (Fin n → ZMod p) where
  toFun vector := Function.update vector j (∑ i, coeff i * vector i)
  invFun vector := Function.update vector j ((vector j - rest coeff j vector) / coeff j)
  left_inv vector := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self, rest_update]
      rw [total_eq coeff j]
      simp [hj]
    · simp only [Function.update_of_ne hi]
  right_inv vector := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self]
      rw [total_eq coeff j, rest_update, Function.update_self]
      field_simp [hj]
      ring
    · simp only [Function.update_of_ne hi]

theorem pivot_apply (coeff : Fin n → ZMod p) (j : Fin n) (hj : coeff j ≠ 0)
    (vector : Fin n → ZMod p) : pivotEquiv coeff j hj vector j = ∑ i, coeff i * vector i := by
  exact Function.update_self j _ _

theorem coordinate_law (j : Fin n) :
    (vectorProgram p n).law.map (fun vector => vector j) =
      (uniformLaw p (Nat.Prime.pos Fact.out)).map ((ZMod.finEquiv p).toEquiv) := by
  rw [vectorProgram, Program.law_map, PMF.map_comp]
  change (Program.iid n (Program.uniform p (Nat.Prime.pos Fact.out))).law.map
    (((ZMod.finEquiv p).toEquiv) ∘ (fun vector => vector j)) = _
  rw [← PMF.map_comp, Program.iid_coordinate_law, Program.law_uniform]

theorem linear_zero_mass (coeff : Fin n → ZMod p) (j : Fin n) (hj : coeff j ≠ 0) :
    (vectorProgram p n).law.toOuterMeasure {vector | (∑ i, coeff i * vector i) = 0} =
      (p : ENNReal)⁻¹ := by
  have h := congrArg (fun law : PMF (Fin n → ZMod p) =>
    law.map (fun vector => vector j)) (vector_law_equiv (pivotEquiv coeff j hj))
  simp only [PMF.map_comp, Function.comp_def, pivot_apply] at h
  have hm : ((vectorProgram p n).law.map (fun vector => ∑ i, coeff i * vector i)) 0 =
      (p : ENNReal)⁻¹ := by
    rw [h, coordinate_law, PairwiseGenerator.map_equiv_apply, uniformLaw_apply]
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] at hm
  exact hm

/-- False acceptance is bounded for an incorrect product, rather than for an
unspecified mathematical surrogate of the executable checker. -/
theorem false_accept_bound (A B C : MatrixN p n) (hwrong : A * B ≠ C) :
    (vectorProgram p n).law.toOuterMeasure {vector | check A B C vector = true} ≤
      (p : ENNReal)⁻¹ := by
  have hd : A * B - C ≠ 0 := sub_ne_zero.mpr hwrong
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  change (A * B - C) i j ≠ 0 at hj
  apply (OuterMeasure.mono _ ?_).trans (linear_zero_mass ((A * B - C) i) j hj).le
  intro vector hvector
  change check A B C vector = true at hvector
  have hv : A *ᵥ (B *ᵥ vector) = C *ᵥ vector := of_decide_eq_true (by
    simpa only [check_eq] using hvector)
  have he : (A * B - C) *ᵥ vector = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hv, sub_self]
  exact congrFun he i

def program (A B C : MatrixN p n) : Program Bool := rand do
  let vector ← vectorProgram p n
  return check A B C vector

theorem program_false_accept (A B C : MatrixN p n) (hwrong : A * B ≠ C) :
    (program A B C).law true ≤ (p : ENNReal)⁻¹ := by
  change ((vectorProgram p n).map (check A B C)).law true ≤ _
  rw [Program.law_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact false_accept_bound A B C hwrong

def seedVector {n : Nat} (seeds : FieldSeeds.Seeds n) : Fin n → ZMod Seed64.prime :=
  fun i => ZMod.finEquiv Seed64.prime (seeds i).1

theorem seedVector_law (n : Nat) :
    (Program.iid n (PairwiseGenerator.seedProgram (p := Seed64.prime))).law.map seedVector =
      (vectorProgram Seed64.prime n).law := by
  rw [← Program.law_map, vectorProgram]
  change ((Program.iid n (PairwiseGenerator.seedProgram (p := Seed64.prime))).map
    (fun values i => ZMod.finEquiv Seed64.prime (values i).1)).law =
    ((Program.iid n (Program.uniform Seed64.prime Seed64.prime_isPrime.pos)).map
      (fun values i => ZMod.finEquiv Seed64.prime (values i))).law
  rw [Program.iid_map n (PairwiseGenerator.seedProgram (p := Seed64.prime))
    (fun pair => ZMod.finEquiv Seed64.prime pair.1),
    Program.iid_map n (Program.uniform Seed64.prime Seed64.prime_isPrime.pos)
      (ZMod.finEquiv Seed64.prime)]
  apply Program.law_iid_congr
  rw [Program.law_map, Program.law_map]
  have h : (PairwiseGenerator.seedProgram (p := Seed64.prime)).law.map Prod.fst =
      (Program.uniform Seed64.prime Seed64.prime_isPrime.pos).law := by
    simp only [PairwiseGenerator.seedProgram, Program.pair, Program.law_joint_fst]
  have hm := congrArg (fun law : PMF (Fin Seed64.prime) =>
    law.map (ZMod.finEquiv Seed64.prime)) h
  simpa only [PMF.map_comp, Function.comp_def] using hm

/-- The IO-facing checker consumes an entire jointly sourced word vector.
Rejection is an explicit unavailable result and never an acceptance. -/
def seededCheck (A B C : MatrixN Seed64.prime n) (words : EntropyVector.Words n) : Option Bool :=
  (FieldSeeds.decode words).map (fun seeds => check A B C (seedVector seeds))

theorem seededCheck_none (A B C : MatrixN Seed64.prime n) (words : EntropyVector.Words n) :
    seededCheck A B C words = none ↔ FieldSeeds.decode words = none := by
  simp only [seededCheck, Option.map_eq_none_iff]

/-- A guarantee for the actual word-vector execution. It uses its stated
uniform joint reference law, not a cryptographic or idealized PRNG assumption. -/
theorem seeded_false_accept_bound (A B C : MatrixN Seed64.prime n) (hwrong : A * B ≠ C) :
    (EntropyVector.seedProgram n).law.toOuterMeasure {words | seededCheck A B C words = some true} ≤
      (Seed64.prime : ENNReal)⁻¹ := by
  let event : FieldSeeds.Seeds n → Prop := fun seeds => check A B C (seedVector seeds) = true
  have h := FieldSeeds.supported_event_le n event
  have hset : {words | seededCheck A B C words = some true} =
      {words | Seed64.supported event (FieldSeeds.decode words)} := by
    ext words
    cases he : FieldSeeds.decode words <;> simp [seededCheck, he, Seed64.supported, event]
  rw [hset]
  apply h.trans
  have hl := PMF.toOuterMeasure_map_apply seedVector
    (Program.iid n (PairwiseGenerator.seedProgram (p := Seed64.prime))).law
    {vector | check A B C vector = true}
  rw [seedVector_law] at hl
  exact hl.symm.le.trans (false_accept_bound A B C hwrong)

end Stochastic.Freivalds
