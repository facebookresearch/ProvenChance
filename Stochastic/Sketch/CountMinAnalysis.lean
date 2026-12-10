-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountMin
public import Stochastic.Sketch.CountMinMoments
@[expose] public section
namespace Stochastic.CountMin
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def noise (b : Nat) (values : Coefficients) (key : Key) : List Update → Nat
  | [] => 0
  | (point,weight)::rest =>
    (if point=key then 0 else if nativeBucket b values point=nativeBucket b values key then weight else 0)+
      noise b values key rest

theorem bucket_count_decomposition (b : Nat) (values : Coefficients) (key : Key)
    (entries : List Update) :
    bucketCount b values (nativeBucket b values key) entries =
      frequency key entries+noise b values key entries := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    simp only [bucketCount,frequency,noise,ih]
    by_cases h : head.1=key
    · simp only [h,↓reduceIte,Nat.zero_add]
      omega
    · simp only [h,↓reduceIte,Nat.zero_add]
      split <;> omega

theorem noise_le_mass (b : Nat) (values : Coefficients) (key : Key)
    (entries : List Update) : noise b values key entries ≤ mass entries := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    simp only [noise,mass]
    split
    · omega
    · split <;> omega

theorem query_decomposition (b : Nat) (source : EntropyVector.Words 1)
    (entries : List Update) (key : Key) :
    query (build b source entries) key = frequency key entries+noise b (coefficients source) key entries := by
  rw [query_build,bucket_count_decomposition]

noncomputable def excess (b : Nat) (key : Key) (entries : List Update)
    (source : EntropyVector.Words 1) : ℝ := (noise b (coefficients source) key entries : ℝ)

theorem excess_nonneg (b : Nat) (key : Key) (entries : List Update) (source : EntropyVector.Words 1) :
    0 ≤ excess b key entries source := Nat.cast_nonneg _

theorem excess_measurable (b : Nat) (key : Key) (entries : List Update) :
    Measurable (excess b key entries) := by
  change Measurable ((fun digits : Fin (1*2) → Key =>
    (noise b (Vector.ofFn digits) key entries : ℝ)) ∘ BinaryGenerator.wordEquiv 1)
  exact (measurable_of_finite _).comp (BinaryGenerator.measurable_wordEquiv 1)

theorem excess_memLp (b : Nat) (key : Key) (entries : List Update) (p : ℝ≥0∞) :
    MemLp (excess b key entries) p (EntropyVector.seedProgram 1).law.toMeasure := by
  apply MemLp.of_bound (excess_measurable b key entries).aestronglyMeasurable (mass entries : ℝ)
  apply Filter.Eventually.of_forall
  intro source
  rw [Real.norm_eq_abs,abs_of_nonneg (excess_nonneg b key entries source)]
  change (noise b (coefficients source) key entries : ℝ) ≤ (mass entries : ℝ)
  exact_mod_cast noise_le_mass b (coefficients source) key entries

theorem excess_cons (b : Nat) (key : Key) (point : Key) (weight : Nat) (rest : List Update)
    (source : EntropyVector.Words 1) :
    excess b key ((point,weight)::rest) source =
      (if point=key then 0 else (weight : ℝ)*collision b point key source)+excess b key rest source := by
  unfold excess
  simp only [noise,Nat.cast_add,nativeBucket_eq]
  by_cases hp : point=key
  · simp [hp]
  · by_cases hc : bucket b point source=bucket b key source <;> simp [hp,hc,collision]

theorem collision_memLp (b : Nat) (i j : Key) (p : ℝ≥0∞) :
    MemLp (collision b i j) p (EntropyVector.seedProgram 1).law.toMeasure := by
  have hm : Measurable (collision b i j) := by
    change Measurable ((fun pair : Fin (2^b) × Fin (2^b) =>
      if pair.1=pair.2 then (1 : ℝ) else 0) ∘ fun source => (bucket b i source,bucket b j source))
    exact (Measurable.of_discrete).comp ((measurable_bucket b i).prodMk (measurable_bucket b j))
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro source
  by_cases h : bucket b i source=bucket b j source <;> simp [collision,h]

theorem excess_integral (b : Nat) (hb : b ≤ 32) (key : Key) (entries : List Update) :
    (∫ source, excess b key entries source ∂(EntropyVector.seedProgram 1).law.toMeasure) =
      ((mass entries : ℝ)-(frequency key entries : ℝ))/((2^b : Nat) : ℝ) := by
  induction entries with
  | nil => simp [excess,noise,mass,frequency]
  | cons head rest ih =>
    rcases head with ⟨point,weight⟩
    simp_rw [excess_cons]
    rw [integral_add]
    · rw [ih]
      by_cases h : point=key
      · simp only [h,↓reduceIte,integral_zero,mass,frequency,Nat.cast_add]
        ring
      · simp only [h,↓reduceIte]
        rw [integral_const_mul,collision_integral b hb point key h]
        simp only [mass,frequency,h,↓reduceIte,Nat.cast_add,Nat.cast_zero]
        ring
    · by_cases h : point=key
      · simp only [h,↓reduceIte]
        exact integrable_const (0 : ℝ)
      · simp only [h,↓reduceIte]
        exact ((collision_memLp b point key 1).integrable (by norm_num)).const_mul _
    · exact (excess_memLp b key rest 1).integrable (by norm_num)

end Stochastic.CountMin
