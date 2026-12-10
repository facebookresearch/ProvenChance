-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchSymbolMoments
public import Stochastic.Sketch.AMS
@[expose] public section
namespace Stochastic.CountSketch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

abbrev Key := Fin BinaryGenerator.cardinal
abbrev Coefficients := AMS.Coefficients

def nativeHash (values : Coefficients) (key : Key) : Key :=
  BinaryGenerator.index (fun i : Fin 4 => values[i.val]) key

theorem nativeHash_eq (source : EntropyVector.Words 2) (key : Key) :
    nativeHash (AMS.coefficients source) key=BinaryGenerator.seededIndex source key := by
  simp only [nativeHash,AMS.coefficients,Vector.getElem_ofFn,BinaryGenerator.seededIndex]

theorem index_law (key : Key) :
    (EntropyVector.seedProgram 2).law.map (fun source => BinaryGenerator.seededIndex source key) =
      (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law := by
  have ht := BinaryGenerator.tuple_law (n := 2) (fun _ : Fin 1 => key)
    (fun _ _ _ => Subsingleton.elim _ _) (by decide : 1 ≤ 2*2)
    (by decide : 2*2 ≤ BinaryGenerator.cardinal)
  have h := congrArg (fun law : PMF (Fin 1 → Key) => law.map (fun values => values 0)) ht
  rw [FinitePolynomial.seedProgram,RademacherFamily.iid_coordinate_law] at h
  simpa only [PMF.map_comp,Function.comp_def] using h

theorem observable_integral (key : Key) (f : Key → ℝ) :
    (∫ source, f (BinaryGenerator.seededIndex source key) ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      ∫ value, f value ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure := by
  have hm : (EntropyVector.seedProgram 2).law.toMeasure.map
      (fun source => BinaryGenerator.seededIndex source key) =
      (Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (BinaryGenerator.measurable_seededIndex key),index_law]
  rw [← hm]
  exact (integral_map (BinaryGenerator.measurable_seededIndex key).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable).symm

theorem observable_product {t : Nat} (sites : Fin t → Key) (hs : Function.Injective sites)
    (ht : t ≤ 4) (f : Fin t → Key → ℝ) :
    (∫ source, ∏ i : Fin t, f i (BinaryGenerator.seededIndex source (sites i))
      ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      ∏ i : Fin t, ∫ value, f i value
        ∂(Program.uniform BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).law.toMeasure := by
  have hi := (BinaryGenerator.independent_tuple (n := 2) sites hs ht
    (by decide : 2*2 ≤ BinaryGenerator.cardinal)).comp f (fun _ => Measurable.of_discrete)
  have hm (i : Fin t) : AEStronglyMeasurable
      (fun source => f i (BinaryGenerator.seededIndex source (sites i)))
      (EntropyVector.seedProgram 2).law.toMeasure :=
    ((Measurable.of_discrete (f := f i)).comp (BinaryGenerator.measurable_seededIndex (sites i))).aestronglyMeasurable
  calc
    _ = ∏ i : Fin t, ∫ source, f i (BinaryGenerator.seededIndex source (sites i))
        ∂(EntropyVector.seedProgram 2).law.toMeasure := by
      with_unfolding_all exact hi.integral_fun_prod_eq_prod_integral hm
    _ = _ := by simp_rw [observable_integral]

end Stochastic.CountSketch
