-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchAnalysis
public import Stochastic.Sketch.CountSketchMoments
@[expose] public section
namespace Stochastic.CountSketch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable def errorTerm (b : Nat) (f : Key → ℝ) (q i : Key) (source : EntropyVector.Words 2) : ℝ :=
  if i=q then 0 else f i*kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q)

noncomputable def offQueryEnergy (f : Key → ℝ) (q : Key) : ℝ :=
  ∑ i : Key, if i=q then 0 else (f i)^2

theorem error_mean (b : Nat) (hb : b < 32) (f : Key → ℝ) (q : Key) :
    (∫ source, errorValue b f q source ∂(EntropyVector.seedProgram 2).law.toMeasure)=0 := by
  unfold errorValue
  rw [integral_finsetSum _ (fun _ _ => word_integrable _)]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i=q
  · simp [hi]
  · simp only [hi,↓reduceIte]
    rw [integral_const_mul,kernel_mean b hb i q hi,mul_zero]

theorem error_term_product (b : Nat) (hb : b < 32) (f : Key → ℝ) (q i j : Key) :
    (∫ source, errorTerm b f q i source*errorTerm b f q j source
      ∂(EntropyVector.seedProgram 2).law.toMeasure)=
      if i=j then (if i=q then 0 else (f i)^2/((2^b : Nat) : ℝ)) else 0 := by
  by_cases hi : i=q
  · subst i
    simp [errorTerm]
  · by_cases hj : j=q
    · subst j
      simp [errorTerm,hi]
    · simp only [errorTerm,hi,hj,↓reduceIte]
      by_cases hij : i=j
      · subst j
        simp only [↓reduceIte]
        have he (source : EntropyVector.Words 2) :
            (f i*kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q))*
            (f i*kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q))=
            (f i)^2*(kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q))^2 := by ring
        simp_rw [he]
        rw [integral_const_mul,kernel_second b hb i q hi]
        ring
      · simp only [hij,↓reduceIte]
        have he (source : EntropyVector.Words 2) :
            (f i*kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q))*
            (f j*kernel b (BinaryGenerator.seededIndex source j) (BinaryGenerator.seededIndex source q))=
            (f i*f j)*(kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q)*
              kernel b (BinaryGenerator.seededIndex source j) (BinaryGenerator.seededIndex source q)) := by ring
        simp_rw [he]
        rw [integral_const_mul,kernel_cross b hb i j q hij hi hj,mul_zero]

theorem error_second (b : Nat) (hb : b < 32) (f : Key → ℝ) (q : Key) :
    (∫ source, (errorValue b f q source)^2 ∂(EntropyVector.seedProgram 2).law.toMeasure)=
      offQueryEnergy f q/((2^b : Nat) : ℝ) := by
  have he (source : EntropyVector.Words 2) :
      (errorValue b f q source)^2=∑ i : Key, ∑ j : Key, errorTerm b f q i source*errorTerm b f q j source := by
    change (∑ i : Key, errorTerm b f q i source)^2=_
    rw [pow_two,Fintype.sum_mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => word_integrable _)]
  simp_rw [integral_finsetSum _ (fun _ _ => word_integrable _),error_term_product b hb]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  unfold offQueryEnergy
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=q <;> simp [hi]

theorem error_L2 (b : Nat) (f : Key → ℝ) (q : Key) :
    MemLp (errorValue b f q) 2 (EntropyVector.seedProgram 2).law.toMeasure := by
  let : Finite (EntropyVector.Words 2) := finite_words 2
  have hm : AEStronglyMeasurable (errorValue b f q) (EntropyVector.seedProgram 2).law.toMeasure :=
    (measurable_of_finite (errorValue b f q)).aestronglyMeasurable
  exact eLpNorm_lt_top_of_finite hm

theorem error_variance (b : Nat) (hb : b < 32) (f : Key → ℝ) (q : Key) :
    variance (errorValue b f q) (EntropyVector.seedProgram 2).law.toMeasure=
      offQueryEnergy f q/((2^b : Nat) : ℝ) := by
  rw [variance_eq_sub (error_L2 b f q)]
  simp only [Pi.pow_apply]
  rw [error_second b hb,error_mean b hb]
  ring

theorem query_unbiased (b : Nat) (hb : b < 32) (entries : List Update) (q : Key) :
    (∫ source, (query (build b source entries) q : ℝ) ∂(EntropyVector.seedProgram 2).law.toMeasure)=
      (frequency q entries : ℝ) := by
  have he (source : EntropyVector.Words 2) : (query (build b source entries) q : ℝ)=
      (frequency q entries : ℝ)+errorValue b (fun point => (frequency point entries : ℝ)) q source := by
    rw [query_build_cast,sum_decomposition]
  simp_rw [he]
  rw [integral_add (integrable_const _) (word_integrable _),integral_const,error_mean b hb]
  simp

end Stochastic.CountSketch
