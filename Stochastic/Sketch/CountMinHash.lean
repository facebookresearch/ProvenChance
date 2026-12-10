-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.HashBucket
public import Mathlib.Probability.Independence.Integration
@[expose] public section
namespace Stochastic.CountMin
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

abbrev Key := Fin BinaryGenerator.cardinal
abbrev Coefficients := Vector Key 2

def coefficients (source : EntropyVector.Words 1) : Coefficients :=
  Vector.ofFn (BinaryGenerator.wordEquiv 1 source)

def nativeHash (values : Coefficients) (key : Key) : Key :=
  BinaryGenerator.index (fun i : Fin 2 => values[i.val]) key

theorem nativeHash_eq (source : EntropyVector.Words 1) (key : Key) :
    nativeHash (coefficients source) key = BinaryGenerator.seededIndex source key := by
  simp only [nativeHash,coefficients,Vector.getElem_ofFn,BinaryGenerator.seededIndex]

def nativeBucket (b : Nat) (values : Coefficients) (key : Key) : Fin (2^b) :=
  ⟨(nativeHash values key).val % 2^b,Nat.mod_lt _ (Nat.two_pow_pos b)⟩

def bucket (b : Nat) (key : Key) (source : EntropyVector.Words 1) : Fin (2^b) :=
  HashBucket.lowTicket b (BinaryGenerator.seededIndex source key)

theorem nativeBucket_eq (b : Nat) (source : EntropyVector.Words 1) (key : Key) :
    nativeBucket b (coefficients source) key = bucket b key source := by
  apply Fin.ext
  simp only [nativeBucket,bucket,HashBucket.lowTicket_value,nativeHash_eq]

theorem measurable_bucket (b : Nat) (key : Key) : Measurable (bucket b key) :=
  (Measurable.of_discrete (f := HashBucket.lowTicket b)).comp
    (BinaryGenerator.measurable_seededIndex key)

theorem bucket_law (b : Nat) (hb : b ≤ 32) (key : Key) :
    (EntropyVector.seedProgram 1).law.map (bucket b key) =
      (Program.uniform (2^b) (Nat.two_pow_pos b)).law := by
  have htuple := BinaryGenerator.tuple_law (n := 1) (fun _ : Fin 1 => key)
    (fun _ _ _ => Subsingleton.elim _ _) (by decide : 1 ≤ 1*2)
    (by decide : 1*2 ≤ BinaryGenerator.cardinal)
  have h := congrArg (fun law : PMF (Fin 1 → Key) =>
    law.map (HashBucket.lowTicket b ∘ fun values => values 0)) htuple
  rw [← PMF.map_comp,← PMF.map_comp,FinitePolynomial.seedProgram,
    RademacherFamily.iid_coordinate_law,HashBucket.lowTicket_law b hb] at h
  simp only [PMF.map_comp,Function.comp_def] at h
  with_unfolding_all exact h

theorem buckets_independent (b : Nat) (i j : Key) (hij : i ≠ j) :
    IndepFun (bucket b i) (bucket b j) (EntropyVector.seedProgram 1).law.toMeasure := by
  let sites : Fin 2 → Key := fun k => if k=0 then i else j
  have hs : Function.Injective sites := by
    intro a c h
    fin_cases a <;> fin_cases c
    · rfl
    · exact (hij (by simpa [sites] using h)).elim
    · exact (hij (by simpa [sites] using h.symm)).elim
    · rfl
  have h := BinaryGenerator.independent_tuple (n := 1) sites hs
    (by decide : 2 ≤ 1*2) (by decide : 1*2 ≤ BinaryGenerator.cardinal)
  have hp := (h.indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
    (Measurable.of_discrete (f := HashBucket.lowTicket b))
    (Measurable.of_discrete (f := HashBucket.lowTicket b))
  change IndepFun
    (fun source => HashBucket.lowTicket b (BinaryGenerator.seededIndex source i))
    (fun source => HashBucket.lowTicket b (BinaryGenerator.seededIndex source j)) _
  simpa only [sites,Function.comp_def,ite_eq_left (rfl : (0 : Fin 2)=0),
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using hp

end Stochastic.CountMin
