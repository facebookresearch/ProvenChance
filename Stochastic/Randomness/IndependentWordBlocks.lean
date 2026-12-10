-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.DualKeyBind
@[expose] public section
namespace Stochastic.IndependentWordBlocks
open scoped ENNReal

/-- Two key buffers may have different lengths; their complete joint law
is obtained from one chronological entropy vector. -/
def split (a b : Nat) : EntropyVector.Words (a+b) ≃
    EntropyVector.Words a × EntropyVector.Words b where
  toFun words := (fun i => words (i.castAdd b),fun i => words (i.natAdd a))
  invFun pair := Fin.append pair.1 pair.2
  left_inv words := Fin.append_castAdd_natAdd
  right_inv pair := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

open scoped Classical in
private theorem pair_map_apply {α β : Type*} (p : PMF β) (a x : α) (y : β) :
    (p.map (fun b => (a,b))) (x,y)=if x=a then p y else 0 := by
  by_cases same : x=a
  · subst x
    simp [PMF.map_apply]
  · simp [PMF.map_apply,Prod.mk.injEq,same]

theorem split_law (a b : Nat) :
    (EntropyVector.seedProgram (a+b)).law.map (split a b)=
      (EntropyVector.seedProgram a).law.bind (fun left =>
        (EntropyVector.seedProgram b).law.map (fun right => (left,right))) := by
  classical
  ext pair
  rcases pair with ⟨left,right⟩
  rw [PairwiseGenerator.map_equiv_apply,EntropyVector.seed_mass,PMF.bind_apply]
  simp only [pair_map_apply,mul_ite,mul_zero,EntropyVector.seed_mass]
  rw [tsum_ite_eq' left]
  exact pow_add ((UInt64.size : ENNReal)⁻¹) a b

theorem bind_law {α : Type} (a b : Nat) (f : EntropyVector.Words a → EntropyVector.Words b → α) :
    (EntropyVector.seedProgram (a+b)).law.map (fun words =>
      f ((split a b words).1) ((split a b words).2))=
        (EntropyVector.seedProgram a).law.bind (fun left =>
          (EntropyVector.seedProgram b).law.map (f left)) := by
  have h := congrArg (fun p => p.map (fun pair => f pair.1 pair.2)) (split_law a b)
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def] at h
  exact h

end Stochastic.IndependentWordBlocks
