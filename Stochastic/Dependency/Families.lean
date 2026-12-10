-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Dependency.Conditional

@[expose] public section

/-! Joint independence and full product laws for arbitrary families of
measurable computations with disjoint recorded sampling footprints. The
argument proves all finite intersections, not merely pairwise independence.
-/

namespace Stochastic.FootprintValue

open MeasureTheory ProbabilityTheory

variable {Base I : Type*} [MeasurableSpace Base]
  {α : I → Type*} [∀ i, MeasurableSpace (α i)]

def gather (values : (i : I) → FootprintValue Base (α i)) :
    FootprintValue Base ((i : I) → α i) where
  sites := ⋃ i, (values i).sites
  evaluate tape i := (values i).evaluate (fun site =>
    tape ⟨site.val,Set.mem_iUnion.mpr ⟨i,site.property⟩⟩)
  measurable_evaluate := Measurable.of_eval (fun i => (values i).measurable_evaluate.comp
    (Measurable.of_eval (fun _ => measurable_pi_apply _)))

theorem gather_realize (values : (i : I) → FootprintValue Base (α i)) (tape : Nat → Base) :
    (gather values).realize tape = fun i => (values i).realize tape := rfl

theorem independent_family (values : (i : I) → FootprintValue Base (α i))
    (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)]
    (hdisjoint : Pairwise (fun i j => Disjoint (values i).sites (values j).sites)) :
    iIndepFun (fun i => (values i).realize) (Measure.infinitePi μ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert i S hi ih =>
    intro hsets
    have hS : ∀ j, j ∈ S → MeasurableSet (sets j) :=
      fun j hj => hsets j (Finset.mem_insert_of_mem hj)
    let joint := gather (fun j : S => values j.val)
    have hd : Disjoint (values i).sites joint.sites := by
      change Disjoint (values i).sites (⋃ j : S, (values j.val).sites)
      rw [Set.disjoint_iUnion_right]
      intro j
      apply hdisjoint
      intro he
      exact hi (he.symm ▸ j.property)
    let event : Set ((j : S) → α j.val) :=
      ⋂ j : S, (fun tuple : (j : S) → α j.val => tuple j) ⁻¹' sets j.val
    have hmeas : MeasurableSet event := by
      exact MeasurableSet.iInter (fun j => (hS j.val j.property).preimage (measurable_pi_apply j))
    have hpre : joint.realize ⁻¹' event = ⋂ j ∈ S, (values j).realize ⁻¹' sets j := by
      ext tape
      dsimp only [joint,event]
      simp only [Set.mem_iInter,Set.mem_preimage,gather_realize]
      exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j.val j.property⟩
    have hmeasure := ((values i).independent joint μ hd).measure_inter_preimage_eq_mul
      (sets i) event (hsets i (Finset.mem_insert_self i S)) hmeas
    rw [hpre] at hmeasure
    have hinsert : (⋂ j ∈ insert i S, (values j).realize ⁻¹' sets j) =
        (values i).realize ⁻¹' sets i ∩ ⋂ j ∈ S, (values j).realize ⁻¹' sets j := by
      ext tape
      simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_inter_iff,Finset.mem_insert]
      constructor
      · intro h
        exact ⟨h i (Or.inl rfl),fun j hj => h j (Or.inr hj)⟩
      · rintro ⟨hfirst,hrest⟩ j (rfl | hj)
        · exact hfirst
        · exact hrest j hj
    rw [hinsert,hmeasure,Finset.prod_insert hi,ih hS]

theorem family_law (values : (i : I) → FootprintValue Base (α i))
    (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)]
    (hdisjoint : Pairwise (fun i j => Disjoint (values i).sites (values j).sites)) :
    (Measure.infinitePi μ).map (fun tape i => (values i).realize tape) =
      Measure.infinitePi (fun i => (Measure.infinitePi μ).map (values i).realize) :=
  (independent_family values μ hdisjoint).map_fun_eq_infinitePi_map
    (fun i => (values i).measurable_realize)

def consecutive (Base : Type*) [MeasurableSpace Base] (width index : Nat) :
    FootprintValue Base (Fin width → Base) where
  sites := Set.Ico (index*width) ((index+1)*width)
  evaluate tape i := tape ⟨index*width+i.val,by
    change index*width ≤ index*width+i.val ∧ index*width+i.val < (index+1)*width
    rw [Nat.add_mul,one_mul]
    have := i.isLt
    omega⟩
  measurable_evaluate := Measurable.of_eval (fun _ => measurable_pi_apply _)

theorem consecutive_realize (width index : Nat) (tape : Nat → Base) :
    (consecutive Base width index).realize tape = fun i => tape (index*width+i.val) := rfl

theorem consecutive_disjoint (width : Nat) :
    Pairwise (fun i j => Disjoint (consecutive Base width i).sites (consecutive Base width j).sites) := by
  have hforward (i j : Nat) (h : i < j) :
      Disjoint (consecutive Base width i).sites (consecutive Base width j).sites := by
    have hbound : (i+1)*width ≤ j*width :=
      Nat.mul_le_mul_right width (by omega : i+1 ≤ j)
    apply Set.disjoint_left.mpr
    intro site hleft hright
    change i*width ≤ site ∧ site < (i+1)*width at hleft
    change j*width ≤ site ∧ site < (j+1)*width at hright
    omega
  intro i j hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hforward i j hlt
  · exact (hforward j i hgt).symm

theorem consecutive_independent (width : Nat) (μ : Nat → Measure Base)
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun index tape => (fun i : Fin width => tape (index*width+i.val)))
      (Measure.infinitePi μ) :=
  independent_family (consecutive Base width) μ (consecutive_disjoint width)

end Stochastic.FootprintValue

macro "stoch_iindependence" : tactic =>
  `(tactic| first
    | exact Stochastic.FootprintValue.consecutive_independent _ _
    | apply Stochastic.FootprintValue.independent_family <;> stoch_sites)
