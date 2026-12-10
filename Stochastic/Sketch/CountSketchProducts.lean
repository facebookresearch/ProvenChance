-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchHash
public import Stochastic.Sketch.CountSketchKernel
@[expose] public section
namespace Stochastic.CountSketch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem pair_product_integral (i j : Key) (hij : i ≠ j) (f g : Key → ℝ) :
    (∫ source, f (BinaryGenerator.seededIndex source i)*g (BinaryGenerator.seededIndex source j)
      ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      (∫ value, f value ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure)*
      (∫ value, g value ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure) := by
  let sites : Fin 2 → Key := fun k => if k=0 then i else j
  have hs : Function.Injective sites := by
    intro a c h
    fin_cases a <;> fin_cases c
    · rfl
    · exact (hij (by simpa [sites] using h)).elim
    · exact (hij (by simpa [sites] using h.symm)).elim
    · rfl
  have h := observable_product sites hs (by decide : 2 ≤ 4)
    (fun k : Fin 2 => if k=0 then f else g)
  simpa [Fin.prod_univ_two,sites] using h

theorem triple_product_integral (i j q : Key) (hij : i ≠ j) (hiq : i ≠ q) (hjq : j ≠ q)
    (f g h : Key → ℝ) :
    (∫ source, (f (BinaryGenerator.seededIndex source i)*g (BinaryGenerator.seededIndex source j))*
      h (BinaryGenerator.seededIndex source q) ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      ((∫ value, f value ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure)*
      (∫ value, g value ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure))*
      (∫ value, h value ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure) := by
  let sites : Fin 3 → Key := fun k => if k=0 then i else if k=1 then j else q
  have hs : Function.Injective sites := by
    intro a c heq
    fin_cases a <;> fin_cases c <;> simp_all [sites]
  have ht := observable_product sites hs (by decide : 3 ≤ 4)
    (fun k : Fin 3 => if k=0 then f else if k=1 then g else h)
  simpa [Fin.prod_univ_succ,sites,mul_assoc] using ht

theorem signed_abs (b : Nat) (index : Key) : |signed b index|=1 := by
  unfold signed digitSign
  split <;> norm_num

theorem finite_words (n : Nat) : Finite (EntropyVector.Words n) :=
  Finite.of_injective (EntropyBits.vectorEquiv n) (EntropyBits.vectorEquiv n).injective

theorem word_integrable {n : Nat} (f : EntropyVector.Words n → ℝ) :
    Integrable f (EntropyVector.seedProgram n).law.toMeasure := by
  let : Finite (EntropyVector.Words n) := finite_words n
  exact Integrable.of_finite

theorem kernel_seeded_memLp (b : Nat) (i q : Key) (p : ℝ≥0∞) :
    MemLp (fun source => kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q))
      p (EntropyVector.seedProgram 2).law.toMeasure := by
  have hm : Measurable (fun source : EntropyVector.Words 2 =>
      kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q)) := by
    let : Finite (EntropyVector.Words 2) := finite_words 2
    exact measurable_of_finite _
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro source
  rw [Real.norm_eq_abs]
  unfold kernel
  split
  · rw [abs_mul,signed_abs,signed_abs,mul_one]
  · norm_num

end Stochastic.CountSketch
