-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.LimitedMoments
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Data.Fintype.Card
@[expose] public section

namespace Stochastic.LimitedProduct
open MeasureTheory ProbabilityTheory

/-- Pulling a finite independent family back along an exactly law-preserving
map preserves its complete joint law. -/
theorem independent_pullback {Ω Ω' ι α : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω'} {ν : Measure Ω} (X : ι → Ω → α)
    (mX : ∀ i, Measurable (X i)) (g : Ω' → Ω) (mg : Measurable g)
    (law : μ.map g = ν) (independent : iIndepFun X ν) :
    iIndepFun (fun i ω => X i (g ω)) μ := by
  have : IsProbabilityMeasure ν := independent.isProbabilityMeasure
  have : IsProbabilityMeasure μ := by
    have mapped : (μ.map g) Set.univ = 1 := by rw [law]; exact measure_univ
    rw [Measure.map_apply mg MeasurableSet.univ, Set.preimage_univ] at mapped
    exact ⟨mapped⟩
  have tuple : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr mX
  have joint : μ.map (fun ω i => X i (g ω)) = ν.map (fun ω i => X i ω) := by
    calc
      _ = (μ.map g).map (fun ω i => X i ω) := by
        simpa only [Function.comp_def] using (Measure.map_map tuple mg).symm
      _ = _ := by rw [law]
  have marginal (i : ι) : μ.map (fun ω => X i (g ω)) = ν.map (X i) := by
    calc
      _ = (μ.map g).map (X i) := by
        simpa only [Function.comp_def] using (Measure.map_map (mX i) mg).symm
      _ = _ := by rw [law]
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((mX i).comp mg).aemeasurable)).mpr
  simp only [Function.comp_def]
  rw [joint, independent.map_fun_eq_pi_map (fun i => (mX i).aemeasurable)]
  simp_rw [marginal]

/-- Independent product blocks preserve `k`-wise independence of their
combined output family even when every block has a different finite or
infinite address type. Independence inside a block is used only for the
selected addresses, never promoted to full independence of that block. -/
theorem limited_sigma {ι α : Type*} {Ω κ : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : ∀ i, κ i → Ω i → α) (mX : ∀ i j, Measurable (X i j))
    (k : Nat) (limited : ∀ i, LimitedIndependent k (X i) (μ i)) :
    LimitedIndependent k (fun (site : Sigma κ) (ω : ∀ i, Ω i) =>
      X site.1 site.2 (ω site.1)) (Measure.infinitePi μ) := by
  classical
  intro t sites distinct budget
  let Fiber (i : ι) := {j : Fin t // (sites j).1 = i}
  let selected (i : ι) (j : Fiber i) : κ i :=
    Eq.mp (congrArg κ j.property) (sites j.val).2
  have reconstruct (i : ι) (j : Fiber i) : Sigma.mk i (selected i j) = sites j.val := by
    rcases j with ⟨j, equal⟩
    cases equal
    rfl
  have local_injective (i : ι) : Function.Injective (selected i) := by
    intro a b equal
    apply Subtype.ext
    apply distinct
    calc
      sites a.val = Sigma.mk i (selected i a) := (reconstruct i a).symm
      _ = Sigma.mk i (selected i b) := congrArg (Sigma.mk i) equal
      _ = sites b.val := reconstruct i b
  have local_independent (i : ι) :
      iIndepFun (fun j : Fiber i => X i (selected i j)) (μ i) := by
    let e := Fintype.equivFin (Fiber i)
    have count : Fintype.card (Fiber i) ≤ k :=
      (Fintype.card_subtype_le (fun j : Fin t => (sites j).1 = i)).trans
        (by simpa only [Fintype.card_fin] using budget)
    have selected := limited i (Fintype.card (Fiber i))
      (fun j => selected i (e.symm j)) ((local_injective i).comp e.symm.injective) count
    exact selected.of_precomp e.symm.surjective
  have block_independent :
      iIndepFun (fun i (ω : ∀ i, Ω i) (j : Fiber i) => X i (selected i j) (ω i))
        (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun i ω j => X i (selected i j) ω)
      (fun i => measurable_pi_iff.mpr (fun j => mX i (selected i j)))
  have within_independent (i : ι) :
      iIndepFun (fun (j : Fiber i) (ω : ∀ i, Ω i) => X i (selected i j) (ω i))
        (Measure.infinitePi μ) :=
    independent_pullback (fun j : Fiber i => X i (selected i j))
      (fun j => mX i (selected i j)) (fun ω : ∀ i, Ω i => ω i) (measurable_pi_apply i)
      (Measure.infinitePi_map_eval μ i) (local_independent i)
  have all_selected := iIndepFun_uncurry
    (X := fun i (j : Fiber i) (ω : ∀ i, Ω i) => X i (selected i j) (ω i))
    (fun i j => (mX i (selected i j)).comp (measurable_pi_apply i))
    block_independent within_independent
  let embed : Fin t → Sigma Fiber := fun j => ⟨(sites j).1, ⟨j, rfl⟩⟩
  have embed_injective : Function.Injective embed := by
    intro a b equal
    exact congrArg (fun p : Sigma Fiber => p.2.val) equal
  exact all_selected.precomp embed_injective

end Stochastic.LimitedProduct
