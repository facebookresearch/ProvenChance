-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.PolynomialBlocks
public import Stochastic.Sampling.Speculative
@[expose] public section
namespace Stochastic.DualPolynomialKeys
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Two complete secret coefficient vectors are drawn from one joint source.
The codec partitions chronological words; it does not expand a shorter seed. -/
def split (n : Nat) : EntropyVector.Words (2*n) ≃ (Fin 2 → EntropyVector.Words n) :=
  PolynomialBlocks.reshape 2 n

/-- Every complete pair of key vectors has the full product law. -/
theorem split_law (n : Nat) :
    (EntropyVector.seedProgram (2*n)).law.map (split n)=
      (Program.iid 2 (EntropyVector.seedProgram n)).law := by
  ext keys
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [EntropyVector.seed_mass,Program.law_iid_apply,Fin.prod_univ_two]
  rw [two_mul,pow_add]

/-- Any two deterministic uses of the distinct complete keys are independent.
This includes a draft noise field and an acceptance/correction noise field. -/
theorem independent_uses {n : Nat} {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (left : EntropyVector.Words n → α) (right : EntropyVector.Words n → β)
    :
    IndepFun (fun source => left (split n source 0)) (fun source => right (split n source 1))
      (EntropyVector.seedProgram (2*n)).law.toMeasure := by
  let : Finite (EntropyVector.Words (2*n)) := PolynomialBlocks.finite_words (2*n)
  let : Finite (EntropyVector.Words n) := PolynomialBlocks.finite_words n
  have measureLaw : (EntropyVector.seedProgram (2*n)).law.toMeasure.map (split n)=
      (Program.iid 2 (EntropyVector.seedProgram n)).law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _),split_law]
  have family := Program.independent_iid 2 (EntropyVector.seedProgram n)
  have pair : IndepFun (fun keys : Fin 2 → EntropyVector.Words n => keys 0)
      (fun keys : Fin 2 → EntropyVector.Words n => keys 1)
      ((EntropyVector.seedProgram (2*n)).law.toMeasure.map (split n)) := by
    rw [measureLaw]
    exact family.indepFun (by decide : (0 : Fin 2)≠1)
  have mleft : Measurable (fun keys : Fin 2 → EntropyVector.Words n => left (keys 0)) :=
    measurable_of_finite _
  have mright : Measurable (fun keys : Fin 2 → EntropyVector.Words n => right (keys 1)) :=
    measurable_of_finite _
  have composed := IndepFun.comp pair (measurable_of_finite left) (measurable_of_finite right)
  have joint := composed.map_prod_eq_prod_map_map mleft.aemeasurable mright.aemeasurable
  rw [Measure.map_map (mleft.prodMk mright) (measurable_of_finite (split n)),
      Measure.map_map mleft (measurable_of_finite (split n)),
      Measure.map_map mright (measurable_of_finite (split n))] at joint
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).mpr joint

/-- Both full secret vectors are decoded from exactly one bounded source read. -/
def fromSource (n : Nat) (readBytes : USize → IO ByteArray) : IO (Fin 2 → EntropyVector.Words n) := do
  let words ← EntropyVector.fromSource readBytes (2*n)
  return split n words

end Stochastic.DualPolynomialKeys
