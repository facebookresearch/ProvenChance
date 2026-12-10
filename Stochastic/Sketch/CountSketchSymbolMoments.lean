-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchSymbol
@[expose] public section
namespace Stochastic.CountSketch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def unit (b : Nat) (k : Fin (2^b)) (index : Fin BinaryGenerator.cardinal) : ℝ :=
  if bucket b index=k then 1 else 0

theorem signed_sq (b : Nat) (index : Fin BinaryGenerator.cardinal) : signed b index^2=1 :=
  digitSign_sq _

theorem cell_sq (b : Nat) (k : Fin (2^b)) (index : Fin BinaryGenerator.cardinal) :
    cell b k index^2=unit b k index := by
  by_cases h : bucket b index=k
  · simp only [cell,unit,h,↓reduceIte,one_mul,signed_sq]
  · simp [cell,unit,h]

theorem cell_uniform_integral (b : Nat) (hb : b < 32) (k : Fin (2^b)) :
    (∫ index, cell b k index ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure)=0 := by
  let f : Fin (2^b) × Fin 2 → ℝ := fun pair => (if pair.1=k then 1 else 0)*digitSign pair.2
  have hmap : (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure.map
      (symbol b) = (Program.pair (Program.uniform (2^b) (Nat.two_pow_pos b))
        (Program.uniform 2 (by decide))).law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (Measurable.of_discrete),uniform_symbol b hb]
  have h := integral_map (μ := (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure)
    (Measurable.of_discrete (f := symbol b)).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [hmap,Program.law_pair_toMeasure] at h
  have hf : cell b k = f ∘ symbol b := rfl
  rw [hf]
  calc
    _ = ∫ pair, f pair ∂(Program.uniform (2^b) (Nat.two_pow_pos b)).law.toMeasure.prod
        (Program.uniform 2 (by decide)).law.toMeasure := by with_unfolding_all exact h.symm
    _ = 0 := by
      dsimp only [f]
      rw [integral_prod_mul (fun index : Fin (2^b) => if index=k then (1 : ℝ) else 0)
        digitSign]
      simp only [Program.law_uniform]
      rw [digitSign_mean,mul_zero]

theorem unit_uniform_integral (b : Nat) (hb : b < 32) (k : Fin (2^b)) :
    (∫ index, unit b k index ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure)=
      1/((2^b : Nat) : ℝ) := by
  let f : Fin (2^b) × Fin 2 → ℝ := fun pair => if pair.1=k then 1 else 0
  have hmap : (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure.map
      (symbol b) = (Program.pair (Program.uniform (2^b) (Nat.two_pow_pos b))
        (Program.uniform 2 (by decide))).law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (Measurable.of_discrete),uniform_symbol b hb]
  have h := integral_map (μ := (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure)
    (Measurable.of_discrete (f := symbol b)).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  rw [hmap,Program.law_pair_toMeasure] at h
  have hf : unit b k = f ∘ symbol b := rfl
  rw [hf]
  calc
    _ = ∫ pair, f pair ∂(Program.uniform (2^b) (Nat.two_pow_pos b)).law.toMeasure.prod
        (Program.uniform 2 (by decide)).law.toMeasure := by with_unfolding_all exact h.symm
    _ = _ := by
      dsimp only [f]
      have hp : (fun pair : Fin (2^b) × Fin 2 => if pair.1=k then (1 : ℝ) else 0) =
          fun pair => (if pair.1=k then (1 : ℝ) else 0)*(1 : ℝ) := by simp
      rw [hp,integral_prod_mul (fun index : Fin (2^b) => if index=k then (1 : ℝ) else 0)
        (fun _ : Fin 2 => (1 : ℝ)),integral_const]
      simp only [smul_eq_mul,mul_one,Program.law_uniform]
      rw [PMF.integral_eq_sum]
      simp [uniformLaw_apply,ENNReal.toReal_inv]

end Stochastic.CountSketch
