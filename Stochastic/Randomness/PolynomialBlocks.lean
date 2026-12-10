-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.BinaryGenerator
public import Stochastic.Statistics.SeededTrials
public import Stochastic.Randomness.LimitedMoments
public import Stochastic.Randomness.RademacherFamily
@[expose] public section
set_option maxRecDepth 8192
namespace Stochastic.PolynomialBlocks
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def reshape {α : Type*} (rows width : Nat) :
    (Fin (rows*width) → α) ≃ (Fin rows → Fin width → α) where
  toFun values row position := values (finProdFinEquiv (row,position))
  invFun blocks position :=
    let pair := finProdFinEquiv.symm position
    blocks pair.1 pair.2
  left_inv values := by
    funext position
    exact congrArg values (finProdFinEquiv.apply_symm_apply position)
  right_inv blocks := by
    funext row position
    simp only [Equiv.symm_apply_apply]

theorem reshape_apply {α : Type*} (rows width : Nat) (values : Fin (rows*width) → α)
    (row : Fin rows) (position : Fin width) :
    reshape rows width values row position=values (finProdFinEquiv (row,position)) := rfl

def decodeEquiv (rows width : Nat) :
    (Fin (rows*(width*2)) → Fin BinaryGenerator.cardinal) ≃
      (Fin rows → EntropyVector.Words width) :=
  (reshape rows (width*2)).trans (Equiv.piCongrRight fun _ => (BinaryGenerator.wordEquiv width).symm)

theorem decode_law (rows width : Nat) :
    (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive
      (rows*(width*2))).law.map (decodeEquiv rows width) =
      (Program.iid rows (EntropyVector.seedProgram width)).law := by
  ext blocks
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [FinitePolynomial.seedProgram,Program.law_iid_apply,Program.law_uniform,
    uniformLaw_apply,EntropyVector.seed_mass,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hsize : (UInt64.size : ENNReal) = (BinaryGenerator.cardinal : ENNReal)^2 := by
    norm_num [UInt64.size,BinaryGenerator.cardinal]
  rw [hsize,ENNReal.inv_pow,← pow_mul,← pow_mul]
  congr 1
  ring

def blocks {W : Nat} (rows width : Nat) (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal)
    (source : EntropyVector.Words W) : Fin rows → EntropyVector.Words width :=
  decodeEquiv rows width (fun position => BinaryGenerator.seededIndex source (Fin.castLE horizon position))

def selectedPoints {rows t width : Nat} (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal)
    (sites : Fin t → Fin rows) : Fin (t*(width*2)) → Fin BinaryGenerator.cardinal := fun position =>
  let pair := finProdFinEquiv.symm position
  Fin.castLE horizon (finProdFinEquiv (sites pair.1,pair.2))

theorem selectedPoints_injective {rows t width : Nat}
    (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal) (sites : Fin t → Fin rows)
    (distinct : Function.Injective sites) : Function.Injective (selectedPoints (width := width) horizon sites) := by
  intro i j h
  have hp : (sites (finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2) =
      (sites (finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2) := by
    apply finProdFinEquiv.injective
    apply Fin.ext
    simpa only [selectedPoints,Fin.val_castLE] using congrArg (fun point : Fin BinaryGenerator.cardinal => point.val) h
  apply finProdFinEquiv.symm.injective
  have hr := congrArg (fun pair : Fin rows × Fin (width*2) => pair.1) hp
  have hd := congrArg (fun pair : Fin rows × Fin (width*2) => pair.2) hp
  exact Prod.ext (distinct hr) hd

theorem selected_blocks {W rows t width : Nat}
    (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal) (sites : Fin t → Fin rows)
    (distinct : Function.Injective sites) (ht : t*(width*2) ≤ W*2)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).law.map (fun source => fun row => blocks rows width horizon source (sites row)) =
      (Program.iid t (EntropyVector.seedProgram width)).law := by
  have h := congrArg (fun law : PMF (Fin (t*(width*2)) → Fin BinaryGenerator.cardinal) =>
    law.map (decodeEquiv t width)) (BinaryGenerator.tuple_law
      (selectedPoints horizon sites) (selectedPoints_injective horizon sites distinct) ht hbudget)
  rw [decode_law] at h
  have he : (fun source : EntropyVector.Words W => fun row => blocks rows width horizon source (sites row)) =
      (fun source : EntropyVector.Words W => decodeEquiv t width
        (fun position => BinaryGenerator.seededIndex source (selectedPoints horizon sites position))) := by
    funext source row
    simp only [blocks,decodeEquiv,Equiv.trans_apply,Equiv.piCongrRight_apply,Pi.map_apply]
    apply congrArg (BinaryGenerator.wordEquiv width).symm
    funext position
    simp only [reshape_apply,selectedPoints,Equiv.symm_apply_apply]
  rw [he]
  simpa only [PMF.map_comp,Function.comp_def] using h

theorem finite_words (width : Nat) : Finite (EntropyVector.Words width) :=
  Finite.of_injective (BinaryGenerator.wordEquiv width) (BinaryGenerator.wordEquiv width).injective

theorem measurable_block {W rows width : Nat}
    (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal) (row : Fin rows) :
    Measurable (fun source : EntropyVector.Words W => blocks rows width horizon source row) := by
  let : Finite (EntropyVector.Words W) := finite_words W
  exact measurable_of_finite _

theorem independent_selected {W rows t width : Nat}
    (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal) (sites : Fin t → Fin rows)
    (distinct : Function.Injective sites) (ht : t*(width*2) ≤ W*2)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) :
    iIndepFun (fun row source => blocks rows width horizon source (sites row))
      (EntropyVector.seedProgram W).law.toMeasure := by
  have htuple : (EntropyVector.seedProgram W).law.toMeasure.map
      (fun source => fun row => blocks rows width horizon source (sites row)) =
      Measure.pi (fun _ : Fin t => (EntropyVector.seedProgram width).law.toMeasure) := by
    rw [PMF.toMeasure_map _ _ (measurable_pi_iff.mpr fun row => measurable_block horizon (sites row)),
      selected_blocks horizon sites distinct ht hbudget,Program.law_iid_toMeasure]
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun row => (measurable_block horizon (sites row)).aemeasurable)).mpr
  rw [htuple]
  apply congrArg Measure.pi
  funext row
  have hcoord := congrArg (fun law => law.map (fun values => values row)) htuple
  rw [Measure.map_map (measurable_pi_apply row)
    (measurable_pi_iff.mpr fun j => measurable_block horizon (sites j))] at hcoord
  rw [(measurePreserving_eval (fun _ : Fin t => (EntropyVector.seedProgram width).law.toMeasure) row).map_eq] at hcoord
  exact hcoord.symm

theorem limited_independent {W rows width k : Nat}
    (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal) (hk : k*width ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) :
    LimitedIndependent k (fun (row : Fin rows) (source : EntropyVector.Words W) => blocks rows width horizon source row) (EntropyVector.seedProgram W).law.toMeasure := by
  intro t sites distinct ht
  apply independent_selected horizon sites distinct _ hbudget
  nlinarith [Nat.mul_le_mul_right width ht]

theorem marginal_law {W rows width : Nat}
    (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal) (row : Fin rows)
    (hwidth : width ≤ W) (hbudget : W*2 ≤ BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).law.map (fun source => blocks rows width horizon source row) =
      (EntropyVector.seedProgram width).law := by
  have h := congrArg (fun law : PMF (Fin 1 → EntropyVector.Words width) => law.map (fun values => values 0))
    (selected_blocks horizon (fun _ : Fin 1 => row) (fun _ _ _ => Subsingleton.elim _ _)
      (by nlinarith) hbudget)
  have href := RademacherFamily.iid_coordinate_law (EntropyVector.seedProgram width) (0 : Fin 1)
  simpa only [PMF.map_comp,Function.comp_def] using h.trans href

def coefficients (W : Nat) (source : EntropyVector.Words W) : Vector (Fin BinaryGenerator.cardinal) (W*2) :=
  Vector.ofFn (BinaryGenerator.wordEquiv W source)

def cachedBlocks {W : Nat} (rows width : Nat) (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal)
    (values : Vector (Fin BinaryGenerator.cardinal) (W*2)) : Fin rows → EntropyVector.Words width :=
  decodeEquiv rows width (fun position => BinaryGenerator.index (fun i : Fin (W*2) => values[i.val]) (Fin.castLE horizon position))

theorem cachedBlocks_eq {W : Nat} (rows width : Nat) (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal)
    (source : EntropyVector.Words W) : cachedBlocks rows width horizon (coefficients W source)=
      blocks rows width horizon source := by
  unfold cachedBlocks blocks
  apply congrArg (decodeEquiv rows width)
  funext position
  unfold BinaryGenerator.seededIndex
  apply congrArg (fun values : Fin (W*2) → Fin BinaryGenerator.cardinal => BinaryGenerator.index values (Fin.castLE horizon position))
  funext i
  simp only [coefficients,Vector.getElem_ofFn]

def materialize {W : Nat} (rows width : Nat) (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal)
    (source : EntropyVector.Words W) : Vector (EntropyVector.Words width) rows :=
  let values := coefficients W source
  Vector.ofFn fun row =>
    let words : Vector UInt64 width := Vector.ofFn (cachedBlocks rows width horizon values row)
    fun position => words[position.val]

theorem materialize_entry {W : Nat} (rows width : Nat) (horizon : rows*(width*2) ≤ BinaryGenerator.cardinal)
    (source : EntropyVector.Words W) (row : Fin rows) :
    (materialize rows width horizon source)[row.val]=blocks rows width horizon source row := by
  funext position
  simp only [materialize,Vector.getElem_ofFn,cachedBlocks_eq]

end Stochastic.PolynomialBlocks
