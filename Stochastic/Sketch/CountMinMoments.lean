-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountMinHash
@[expose] public section
namespace Stochastic.CountMin
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def atom {B : Nat} (k x : Fin B) : ℝ := if x=k then 1 else 0

theorem atom_measurable {B : Nat} (k : Fin B) : Measurable (atom k) :=
  Measurable.of_discrete

theorem atom_uniform_integral {B : Nat} (hB : 0 < B) (k : Fin B) :
    (∫ x, atom k x ∂(Program.uniform B hB).law.toMeasure) = 1/(B : ℝ) := by
  rw [Program.law_uniform,PMF.integral_eq_sum]
  simp [uniformLaw_apply,atom,ENNReal.toReal_inv,ENNReal.toReal_natCast]

theorem atom_bucket_integral (b : Nat) (hb : b ≤ 32) (i : Key) (k : Fin (2^b)) :
    (∫ source, atom k (bucket b i source) ∂(EntropyVector.seedProgram 1).law.toMeasure) =
      1/((2^b : Nat) : ℝ) := by
  have hmap : (EntropyVector.seedProgram 1).law.toMeasure.map (bucket b i) =
      (Program.uniform (2^b) (Nat.two_pow_pos b)).law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_bucket b i),bucket_law b hb i]
  rw [← atom_uniform_integral (Nat.two_pow_pos b) k,← hmap]
  exact (integral_map (measurable_bucket b i).aemeasurable
    (atom_measurable k).aestronglyMeasurable).symm

theorem atom_bucket_memLp (b : Nat) (i : Key) (k : Fin (2^b)) (p : ℝ≥0∞) :
    MemLp (fun source => atom k (bucket b i source)) p
      (EntropyVector.seedProgram 1).law.toMeasure := by
  apply MemLp.of_bound ((atom_measurable k).comp (measurable_bucket b i)).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun source => by
    by_cases h : bucket b i source=k <;> simp [atom,h])

theorem collision_as_sum {B : Nat} (x y : Fin B) :
    (if x=y then (1 : ℝ) else 0) = ∑ k : Fin B, atom k x*atom k y := by
  simp only [atom,ite_mul,one_mul,zero_mul]
  simp [eq_comm]

def collision (b : Nat) (i j : Key) (source : EntropyVector.Words 1) : ℝ :=
  if bucket b i source=bucket b j source then 1 else 0

theorem collision_integral (b : Nat) (hb : b ≤ 32) (i j : Key) (hij : i ≠ j) :
    (∫ source, collision b i j source ∂(EntropyVector.seedProgram 1).law.toMeasure) =
      1/((2^b : Nat) : ℝ) := by
  simp_rw [collision,collision_as_sum]
  have hint (k : Fin (2^b)) :
      Integrable (fun source => atom k (bucket b i source)*atom k (bucket b j source))
        (EntropyVector.seedProgram 1).law.toMeasure := by
    with_unfolding_all exact
      (atom_bucket_memLp b i k 2).integrable_mul (atom_bucket_memLp b j k 2)
  rw [integral_finsetSum _ (fun k _ => hint k)]
  have hproduct (k : Fin (2^b)) :
      (∫ source, atom k (bucket b i source)*atom k (bucket b j source)
        ∂(EntropyVector.seedProgram 1).law.toMeasure) =
        (1/((2^b : Nat) : ℝ))^2 := by
    calc
      _ = (∫ source, atom k (bucket b i source) ∂(EntropyVector.seedProgram 1).law.toMeasure)*
          (∫ source, atom k (bucket b j source) ∂(EntropyVector.seedProgram 1).law.toMeasure) := by
        with_unfolding_all exact (
          ((buckets_independent b i j hij).comp (atom_measurable k) (atom_measurable k)).integral_fun_mul_eq_mul_integral
            (atom_bucket_memLp b i k 2).aestronglyMeasurable
            (atom_bucket_memLp b j k 2).aestronglyMeasurable)
      _ = _ := by rw [atom_bucket_integral b hb i k,atom_bucket_integral b hb j k,pow_two]
  simp_rw [hproduct]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hB : ((2^b : Nat) : ℝ) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos b).ne'
  field_simp

end Stochastic.CountMin
