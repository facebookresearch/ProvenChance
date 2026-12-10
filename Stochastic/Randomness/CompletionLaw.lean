-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.CompletionSites

@[expose] public section

/-! The entire parity-completed stream is `k`-wise uniform, including
coordinates selected from different blocks. Each block consumes `k+1`
independent source words and supplies `k+2` rounding words. The extra word
is independent; it is not a repeated coordinate. -/

namespace Stochastic.CompletionLaw

open ParityCompletion CompletionSites

set_option maxHeartbeats 2000000

def reshape (B k q : Nat) : (Fin (B*(k+1)) → Fin q) ≃ (Fin B → Fin (k+1) → Fin q) where
  toFun values block j := values (finProdFinEquiv (block,j))
  invFun values position :=
    let pair := finProdFinEquiv.symm position
    values pair.1 pair.2
  left_inv values := by
    funext position
    obtain ⟨⟨block,j⟩,rfl⟩ := finProdFinEquiv.surjective position
    simp only [Equiv.symm_apply_apply]
  right_inv values := by
    funext block j
    simp only [Equiv.symm_apply_apply]

theorem reshape_apply (B k q : Nat) (values : Fin (B*(k+1)) → Fin q)
    (block : Fin B) (j : Fin (k+1)) :
    reshape B k q values block j = values (finProdFinEquiv (block,j)) := rfl

variable {G : Type*} [AddCommGroup G]

noncomputable def blockEquiv {B k t q : Nat} (encoding : Fin q ≃ G)
    (hself : ∀ x : G, x+x = 0) (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k) (block : Fin B) :
    (Fin (k+1) → Fin q) ≃ (Fin (k+1) → Fin q) := by
  classical
  exact if hp : HasParity sites block then codeSwapEquiv encoding hself (missing sites ht block hp)
    else Equiv.refl _

noncomputable def changeEquiv {B k t q : Nat} (encoding : Fin q ≃ G)
    (hself : ∀ x : G, x+x = 0) (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k) :
    (Fin (B*(k+1)) → Fin q) ≃ (Fin (B*(k+1)) → Fin q) :=
  (reshape B k q).trans
    ((Equiv.piCongrRight (fun block => blockEquiv encoding hself sites ht block)).trans (reshape B k q).symm)

theorem changed_block {B k t q : Nat} (encoding : Fin q ≃ G)
    (hself : ∀ x : G, x+x = 0) (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (values : Fin (B*(k+1)) → Fin q) (block : Fin B) :
    reshape B k q (changeEquiv encoding hself sites ht values) block =
      blockEquiv encoding hself sites ht block (reshape B k q values block) := by
  change (reshape B k q) ((reshape B k q).symm
    ((Equiv.piCongrRight (fun block => blockEquiv encoding hself sites ht block))
      (reshape B k q values))) block = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem changed_coordinate {B k t q : Nat} (encoding : Fin q ≃ G)
    (hself : ∀ x : G, x+x = 0) (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (values : Fin (B*(k+1)) → Fin q) (block : Fin B) (j : Fin (k+1)) :
    changeEquiv encoding hself sites ht values (finProdFinEquiv (block,j)) =
      blockEquiv encoding hself sites ht block (reshape B k q values block) j := by
  have h := congrFun (changed_block encoding hself sites ht values block) j
  rw [reshape_apply] at h
  exact h

theorem change_law {B k t q : Nat} (encoding : Fin q ≃ G)
    (hself : ∀ x : G, x+x = 0) (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k) (hq : 0 < q) :
    (FinitePolynomial.seedProgram q hq (B*(k+1))).law.map (changeEquiv encoding hself sites ht) =
      (FinitePolynomial.seedProgram q hq (B*(k+1))).law := by
  ext values
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [FinitePolynomial.seed_mass]

theorem observed_coordinate {B k t q : Nat} (encoding : Fin q ≃ G)
    (hself : ∀ x : G, x+x = 0) (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (values : Fin (k+1) → Fin q) (i : Fin t) :
    complete encoding values (sites i).2 =
      blockEquiv encoding hself sites ht (sites i).1 values (project sites ht i).2 := by
  classical
  by_cases hi : (sites i).2.val < k
  · simp only [complete,project,hi,↓reduceDIte]
    by_cases hp : HasParity sites (sites i).1
    · simp only [blockEquiv,hp,↓reduceDIte]
      have hn : (⟨(sites i).2.val,by omega⟩ : Fin (k+1)) ≠ (missing sites ht (sites i).1 hp).castSucc := by
        intro he
        exact missing_spec sites ht (sites i).1 hp i rfl
          (by simpa only [Fin.val_castSucc] using congrArg Fin.val he)
      exact (codeSwap_other encoding hself _ values _ hn).symm
    · simp only [blockEquiv,hp,↓reduceDIte,Equiv.refl_apply]
  · by_cases hpi : (sites i).2.val = k
    · have hp : HasParity sites (sites i).1 := ⟨i,rfl,hpi⟩
      simp only [complete,project,hpi,lt_self_iff_false,↓reduceDIte,↓reduceIte,
        blockEquiv,hp]
      exact (codeSwap_same encoding hself _ values).symm
    · simp only [complete,project,hi,hpi,↓reduceDIte,↓reduceIte]
      by_cases hp : HasParity sites (sites i).1
      · simp only [blockEquiv,hp,↓reduceDIte]
        have hn : Fin.last k ≠ (missing sites ht (sites i).1 hp).castSucc := by
          intro he
          have hv := congrArg Fin.val he
          simp only [Fin.val_last,Fin.val_castSucc] at hv
          have hm := (missing sites ht (sites i).1 hp).isLt
          omega
        exact (codeSwap_other encoding hself _ values _ hn).symm
      · simp only [blockEquiv,hp,↓reduceDIte,Equiv.refl_apply]

def observe {B k t q : Nat} (encoding : Fin q ≃ G) (sites : Fin t → Fin B × Fin (k+2))
    (values : Fin (B*(k+1)) → Fin q) : Fin t → Fin q :=
  fun i => complete encoding (reshape B k q values (sites i).1) (sites i).2

noncomputable def flatProject {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (i : Fin t) : Fin (B*(k+1)) := finProdFinEquiv (project sites ht i)

theorem observe_changed {B k t q : Nat} (encoding : Fin q ≃ G)
    (hself : ∀ x : G, x+x = 0) (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (values : Fin (B*(k+1)) → Fin q) (i : Fin t) :
    observe encoding sites values i = changeEquiv encoding hself sites ht values (flatProject sites ht i) := by
  have h := observed_coordinate encoding hself sites ht (reshape B k q values (sites i).1) i
  have hc := changed_coordinate encoding hself sites ht values (project sites ht i).1 (project sites ht i).2
  rw [project_fst] at hc
  have hpair : project sites ht i = ((sites i).1,(project sites ht i).2) :=
    Prod.ext (project_fst sites ht i) rfl
  have hp : finProdFinEquiv ((sites i).1,(project sites ht i).2) = flatProject sites ht i :=
    congrArg finProdFinEquiv hpair.symm
  exact h.trans (hc.symm.trans (congrArg (changeEquiv encoding hself sites ht values) hp))

theorem flatProject_injective {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (hinj : Function.Injective sites) : Function.Injective (flatProject sites ht) := by
  intro i j h
  exact project_injective sites ht hinj (finProdFinEquiv.injective h)

theorem tuple_law {B k t q : Nat} (encoding : Fin q ≃ G)
    (hself : ∀ x : G, x+x = 0) (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (hinj : Function.Injective sites) (hq : 0 < q) :
    (FinitePolynomial.seedProgram q hq (B*(k+1))).law.map (observe encoding sites) =
      (FinitePolynomial.seedProgram q hq t).law := by
  let projection : (Fin (B*(k+1)) → Fin q) → Fin t → Fin q :=
    fun values i => values (flatProject sites ht i)
  have h := congrArg (fun law : PMF (Fin (B*(k+1)) → Fin q) => law.map projection)
    (change_law encoding hself sites ht hq)
  have hp := FinitePolynomial.uniform_projection_law hq
    (⟨flatProject sites ht,flatProject_injective sites ht hinj⟩ : Fin t ↪ Fin (B*(k+1)))
  have hm : (FinitePolynomial.seedProgram q hq (B*(k+1))).law.map
      (fun values i => changeEquiv encoding hself sites ht values (flatProject sites ht i)) =
      (FinitePolynomial.seedProgram q hq t).law := by
    simpa only [PMF.map_comp,Function.comp_def,projection] using h.trans hp
  have hf : observe encoding sites =
      (fun values i => changeEquiv encoding hself sites ht values (flatProject sites ht i)) := by
    funext values i
    exact observe_changed encoding hself sites ht values i
  exact (congrArg (fun f => (FinitePolynomial.seedProgram q hq (B*(k+1))).law.map f) hf).trans hm

end Stochastic.CompletionLaw
