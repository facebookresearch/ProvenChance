-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchProducts
@[expose] public section
namespace Stochastic.CountSketch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem kernel_mean (b : Nat) (hb : b < 32) (i q : Key) (hiq : i ≠ q) :
    (∫ source, kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q)
      ∂(EntropyVector.seedProgram 2).law.toMeasure)=0 := by
  simp_rw [kernel_as_sum]
  rw [integral_finsetSum _ (fun _ _ => word_integrable _)]
  simp_rw [pair_product_integral i q hiq,cell_uniform_integral b hb]
  simp

theorem kernel_sq_as_sum (b : Nat) (x y : Key) :
    kernel b x y^2=∑ k : Fin (2^b), unit b k x*unit b k y := by
  rw [kernel_sq]
  simp only [unit,ite_mul,one_mul,zero_mul]
  simp [eq_comm]

theorem kernel_second (b : Nat) (hb : b < 32) (i q : Key) (hiq : i ≠ q) :
    (∫ source, (kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q))^2
      ∂(EntropyVector.seedProgram 2).law.toMeasure)=1/((2^b : Nat) : ℝ) := by
  simp_rw [kernel_sq_as_sum]
  rw [integral_finsetSum _ (fun _ _ => word_integrable _)]
  simp_rw [pair_product_integral i q hiq,unit_uniform_integral b hb]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hB : ((2^b : Nat) : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos b).ne'
  field_simp

theorem kernel_cross (b : Nat) (hb : b < 32) (i j q : Key)
    (hij : i ≠ j) (hiq : i ≠ q) (hjq : j ≠ q) :
    (∫ source, kernel b (BinaryGenerator.seededIndex source i) (BinaryGenerator.seededIndex source q)*
      kernel b (BinaryGenerator.seededIndex source j) (BinaryGenerator.seededIndex source q)
      ∂(EntropyVector.seedProgram 2).law.toMeasure)=0 := by
  simp_rw [kernel_product_as_sum]
  rw [integral_finsetSum _ (fun _ _ => word_integrable _)]
  simp_rw [triple_product_integral i j q hij hiq hjq,cell_uniform_integral b hb]
  simp

end Stochastic.CountSketch
