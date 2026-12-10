-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketch
@[expose] public section
namespace Stochastic.CountSketch
open scoped BigOperators

theorem frequency_sum (entries : List Update) (f : Key → ℝ) :
    (∑ key : Key, (frequency key entries : ℝ)*f key)=
      (entries.map fun entry => (entry.2 : ℝ)*f entry.1).sum := by
  induction entries with
  | nil => simp [frequency]
  | cons head rest ih =>
    simp only [frequency,Int.cast_add,Int.cast_ite,Int.cast_zero,add_mul]
    rw [Finset.sum_add_distrib,ih]
    simp [ite_mul,eq_comm]

theorem query_cons_cast (b : Nat) (source : EntropyVector.Words 2) (point key : Key)
    (weight : Int) (rest : List Update) :
    (query (build b source ((point,weight)::rest)) key : ℝ)=
      (weight : ℝ)*kernel b (BinaryGenerator.seededIndex source point) (BinaryGenerator.seededIndex source key)+
        (query (build b source rest) key : ℝ) := by
  simp only [query_build,bucketSum,Int.cast_mul,Int.cast_add,Int.cast_ite,Int.cast_zero,
    nativeSign_cast,nativeSymbol_eq,kernel,bucket]
  by_cases h : (symbol b (BinaryGenerator.seededIndex source point)).1=
      (symbol b (BinaryGenerator.seededIndex source key)).1
  · simp only [h,↓reduceIte]
    ring
  · simp only [h,↓reduceIte,mul_zero,zero_add]

theorem query_build_cast (b : Nat) (source : EntropyVector.Words 2) (entries : List Update) (key : Key) :
    (query (build b source entries) key : ℝ)=
      ∑ point : Key, (frequency point entries : ℝ)*
        kernel b (BinaryGenerator.seededIndex source point) (BinaryGenerator.seededIndex source key) := by
  rw [frequency_sum]
  induction entries with
  | nil => simp [query_build,bucketSum]
  | cons head rest ih =>
    rcases head with ⟨point,weight⟩
    rw [query_cons_cast,ih]
    rfl

noncomputable def errorValue (b : Nat) (f : Key → ℝ) (key : Key) (source : EntropyVector.Words 2) : ℝ :=
  ∑ point : Key, if point=key then 0 else f point*
    kernel b (BinaryGenerator.seededIndex source point) (BinaryGenerator.seededIndex source key)

theorem sum_decomposition (b : Nat) (f : Key → ℝ) (key : Key) (source : EntropyVector.Words 2) :
    (∑ point : Key, f point*kernel b (BinaryGenerator.seededIndex source point) (BinaryGenerator.seededIndex source key))=
      f key+errorValue b f key source := by
  have h (point : Key) : f point*kernel b (BinaryGenerator.seededIndex source point)
      (BinaryGenerator.seededIndex source key)=
      (if point=key then f key else 0)+(if point=key then 0 else f point*
        kernel b (BinaryGenerator.seededIndex source point) (BinaryGenerator.seededIndex source key)) := by
    by_cases hp : point=key <;> simp [hp,kernel_self]
  rw [Finset.sum_congr rfl (fun point _ => h point)]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,errorValue]

theorem query_error (b : Nat) (source : EntropyVector.Words 2) (entries : List Update) (key : Key) :
    (query (build b source entries) key : ℝ)-(frequency key entries : ℝ)=
      errorValue b (fun point => (frequency point entries : ℝ)) key source := by
  rw [query_build_cast,sum_decomposition]
  ring

end Stochastic.CountSketch
