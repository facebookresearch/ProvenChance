-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryArithmetic
public import Stochastic.Randomness.FinitePolynomial
public import Stochastic.Randomness.EntropyVector
public import Stochastic.Randomness.Seed64

@[expose] public section

/-! Native polynomial counter streams over the binary degree-32 field.
All 64-bit source words are used, with no field-digit rejection. Two words
supply the four field coefficients of a four-wise stream. The field and the
native carryless arithmetic are proved rather than postulated. -/

namespace Stochastic.BinaryGenerator

open MeasureTheory ProbabilityTheory BinaryField
open scoped BigOperators ENNReal

abbrev cardinal : Nat := 2^32
theorem cardinal_positive : 0 < cardinal := by decide

noncomputable def fieldEncoding : Fin cardinal ≃ Element :=
  BitVec.equivFin.symm.toEquiv.trans BinaryField.wordEquiv

def wordEquiv (n : Nat) : EntropyVector.Words n ≃ (Fin (n*2) → Fin cardinal) where
  toFun source position :=
    let pair := finProdFinEquiv.symm position
    let digits := Seed64.digitsEquiv (source pair.1)
    if pair.2 = 0 then digits.1 else digits.2
  invFun coefficients word := Seed64.digitsEquiv.symm
    (coefficients (finProdFinEquiv (word, 0)), coefficients (finProdFinEquiv (word, 1)))
  left_inv source := by
    funext word
    simp
  right_inv coefficients := by
    funext position
    obtain ⟨⟨word, digit⟩, rfl⟩ := finProdFinEquiv.surjective position
    fin_cases digit <;> simp

theorem measurable_wordEquiv (n : Nat) : Measurable (wordEquiv n) := by
  apply measurable_pi_iff.mpr
  intro position
  let pair := finProdFinEquiv.symm position
  let digit : UInt64 → Fin cardinal := fun source =>
    if pair.2 = 0 then (Seed64.digitsEquiv source).1 else (Seed64.digitsEquiv source).2
  change Measurable (digit ∘ fun source : EntropyVector.Words n => source pair.1)
  have hd : Measurable digit := Measurable.of_discrete
  exact hd.comp (measurable_pi_apply pair.1)

theorem coefficient_law (n : Nat) :
    (EntropyVector.seedProgram n).law.map (wordEquiv n) =
      (FinitePolynomial.seedProgram cardinal cardinal_positive (n*2)).law := by
  ext coefficients
  rw [PairwiseGenerator.map_equiv_apply, EntropyVector.seed_mass, FinitePolynomial.seed_mass]
  have hsize : (UInt64.size : ENNReal) = (cardinal : ENNReal)^2 := by
    norm_num [cardinal, UInt64.size]
  rw [hsize, ENNReal.inv_pow, ← pow_mul, Nat.mul_comm 2 n]

/-- Horner evaluation, with native binary word operations at every step. -/
def evaluate : {k : Nat} → (Fin k → Word) → Word → Word
  | 0, _, _ => 0#32
  | _k+1, coefficients, point =>
      coefficients 0 ^^^ BinaryField.multiply point (evaluate (Fin.tail coefficients) point)

theorem evaluate_encoding {k : Nat} (coefficients : Fin k → Word) (point : Word) :
    encode (evaluate coefficients point) =
      ∑ i : Fin k, encode (coefficients i) * encode point ^ i.val := by
  induction k with
  | zero => simp only [evaluate, encode_zero, Fin.sum_univ_zero]
  | succ k ih =>
      rw [evaluate, encode_xor, encode_multiply, ih]
      simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      simp only [Fin.tail]
      ring

def index {k : Nat} (coefficients : Fin k → Fin cardinal) (point : Fin cardinal) : Fin cardinal :=
  (evaluate (fun i => BitVec.ofFin (coefficients i)) (BitVec.ofFin point)).toFin

theorem index_eq {k : Nat} (coefficients : Fin k → Fin cardinal) (point : Fin cardinal) :
    index coefficients point = FinitePolynomial.index fieldEncoding coefficients point := by
  apply fieldEncoding.injective
  simp only [FinitePolynomial.index, Equiv.apply_symm_apply]
  change encode (BitVec.ofFin (evaluate (fun i => BitVec.ofFin (coefficients i))
    (BitVec.ofFin point)).toFin) = _
  rw [BitVec.ofFin_toFin, evaluate_encoding]
  rfl

def seededIndex {n : Nat} (source : EntropyVector.Words n) (point : Fin cardinal) : Fin cardinal :=
  index (wordEquiv n source) point

theorem measurable_seededIndex {n : Nat} (point : Fin cardinal) :
    Measurable (fun source : EntropyVector.Words n => seededIndex source point) := by
  change Measurable ((fun coefficients => index coefficients point) ∘ wordEquiv n)
  exact Measurable.of_discrete.comp (measurable_wordEquiv n)

theorem measurable_tuple {n t : Nat} (points : Fin t → Fin cardinal) :
    Measurable (fun source : EntropyVector.Words n => fun i => seededIndex source (points i)) := by
  exact measurable_pi_iff.mpr (fun i => measurable_seededIndex (points i))

/-- Every selected tuple of at most twice the source word count has the
full independent uniform law, throughout the entire binary field horizon. -/
theorem tuple_law {n t : Nat} (points : Fin t → Fin cardinal)
    (distinct : Function.Injective points) (ht : t ≤ n*2) (hn : n*2 ≤ cardinal) :
    (EntropyVector.seedProgram n).law.map (fun source i => seededIndex source (points i)) =
      (FinitePolynomial.seedProgram cardinal cardinal_positive t).law := by
  have h := congrArg (fun law : PMF (Fin (n*2) → Fin cardinal) =>
    law.map (fun coefficients i => FinitePolynomial.index fieldEncoding coefficients (points i)))
      (coefficient_law n)
  rw [FinitePolynomial.limited_tuple_law fieldEncoding cardinal_positive points distinct ht hn] at h
  simpa only [PMF.map_comp, Function.comp_def, seededIndex, index_eq] using h

theorem tuple_measure_law {n t : Nat} (points : Fin t → Fin cardinal)
    (distinct : Function.Injective points) (ht : t ≤ n*2) (hn : n*2 ≤ cardinal) :
    (EntropyVector.seedProgram n).law.toMeasure.map (fun source i => seededIndex source (points i)) =
      Measure.pi (fun _ : Fin t => (uniformLaw cardinal cardinal_positive).toMeasure) := by
  rw [PMF.toMeasure_map _ _ (measurable_tuple points), tuple_law points distinct ht hn,
    FinitePolynomial.seedProgram, Program.law_iid_toMeasure]
  simp only [Program.law_uniform]

theorem independent_tuple {n t : Nat} (points : Fin t → Fin cardinal)
    (distinct : Function.Injective points) (ht : t ≤ n*2) (hn : n*2 ≤ cardinal) :
    iIndepFun (fun i source => seededIndex source (points i)) (EntropyVector.seedProgram n).law.toMeasure := by
  have hmarginal (i : Fin t) :
      (EntropyVector.seedProgram n).law.toMeasure.map (fun source => seededIndex source (points i)) =
        (uniformLaw cardinal cardinal_positive).toMeasure := by
    calc
      _ = ((EntropyVector.seedProgram n).law.toMeasure.map
          (fun source j => seededIndex source (points j))).map (fun values => values i) := by
        rw [Measure.map_map (measurable_pi_apply i) (measurable_tuple points)]
        rfl
      _ = _ := by
        rw [tuple_measure_law points distinct ht hn]
        exact (measurePreserving_eval
          (fun _ : Fin t => (uniformLaw cardinal cardinal_positive).toMeasure) i).map_eq
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_seededIndex (points i)).aemeasurable)).mpr
  rw [tuple_measure_law points distinct ht hn]
  exact congrArg Measure.pi (funext fun i => (hmarginal i).symm)

theorem limited_independent (n : Nat) (hn : n*2 ≤ cardinal) :
    LimitedIndependent (n*2) (fun point source => seededIndex source point)
      (EntropyVector.seedProgram n).law.toMeasure := by
  intro t sites hinj ht
  exact independent_tuple sites hinj ht hn

/-- Nonideal source certificates are transported through the executable
counter without asserting a law for a physical entropy source. -/
theorem source_approximation {n : Nat} (source : PMF (EntropyVector.Words n))
    (scale slack : ENNReal) (h : LawApproximation source (EntropyVector.seedProgram n).law scale slack)
    (point : Fin cardinal) :
    LawApproximation (source.map (fun words => seededIndex words point))
      ((EntropyVector.seedProgram n).law.map (fun words => seededIndex words point)) scale slack :=
  h.map _

end Stochastic.BinaryGenerator
