-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Regeneration
public import Mathlib.Probability.ProductMeasure
@[expose] public section
namespace Stochastic.Regeneration
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → β) (R : Ω → Ω)

def infiniteObservations (ω : Ω) (n : Nat) : β := X (R^[n] ω)

theorem measurable_infiniteObservations (hX : Measurable X) (hR : Measurable R) :
    Measurable (infiniteObservations X R) :=
  Measurable.of_eval (fun n => hX.comp (hR.iterate n))

/-- Regeneration proves joint independence for the entire countable output
sequence. Each finite subset is embedded in a certified initial prefix. -/
theorem infinite_iid (hX : Measurable X) (hR : Measurable R) (law : μ.map R=μ)
    (independent : IndepFun X R μ) :
    iIndepFun (fun n : Nat => fun ω => infiniteObservations X R ω n) μ := by
  apply iIndepFun_iff_finset.mpr
  intro S
  let bound := S.sup id+1
  let index : S → Fin bound := fun i => ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have injective : Function.Injective index := by
    intro a b h
    exact Subtype.ext (congrArg Fin.val h)
  exact (finite_iid μ X R hX hR law independent bound).precomp (g := index) injective

/-- The countable sequence law is the constructed product measure. Divergent
outcomes remain values of the output type rather than being discarded. -/
theorem infinite_joint_law (hX : Measurable X) (hR : Measurable R) (law : μ.map R=μ)
    (independent : IndepFun X R μ) :
    μ.map (infiniteObservations X R)=Measure.infinitePi (fun _ : Nat => μ.map X) := by
  apply Measure.eq_infinitePi
  intro S B hB
  rw [Measure.map_apply (measurable_infiniteObservations X R hX hR)
    (MeasurableSet.pi S.countable_toSet (fun i _ => hB i))]
  have he : (infiniteObservations X R) ⁻¹' Set.pi S B =
      ⋂ i ∈ S, (fun ω => infiniteObservations X R ω i) ⁻¹' B i := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_iInter,Finset.mem_coe]
  rw [he,(infinite_iid μ X R hX hR law independent).measure_inter_preimage_eq_mul S (sets := B)
    (fun i _ => hB i)]
  apply Finset.prod_congr rfl
  intro i _
  change μ ((fun ω => X (R^[i] ω)) ⁻¹' B i)=(μ.map X) (B i)
  exact (Measure.map_apply (hX.comp (hR.iterate i)) (hB i)).symm.trans
    (congrArg (fun ν : Measure β => ν (B i)) (coordinate_law μ X R hX hR law i))

end Stochastic.Regeneration
