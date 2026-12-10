-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.ParityCompletion

@[expose] public section

/-! Distinct selected coordinates in parity-completed blocks have distinct
source coordinates after a block-local involution. The missing coordinate
is derived by a finite pigeonhole argument, never supplied as an assumption. -/

namespace Stochastic.CompletionSites

def HasParity {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (block : Fin B) : Prop :=
  ∃ i, (sites i).1 = block ∧ (sites i).2.val = k

theorem exists_missing {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (block : Fin B) (hp : HasParity sites block) :
    ∃ j : Fin k, ∀ i : Fin t, (sites i).1 = block → (sites i).2.val ≠ j.val := by
  classical
  by_contra h
  push Not at h
  choose chosen hchosen using h
  obtain ⟨ip,_,hpar⟩ := hp
  let f : Fin (k+1) → Fin t := fun j =>
    if hj : j.val < k then chosen ⟨j.val,hj⟩ else ip
  have hfval (j : Fin (k+1)) : (sites (f j)).2.val = j.val := by
    dsimp only [f]
    split_ifs with hj
    · exact (hchosen ⟨j.val,hj⟩).2
    · have hlast : j.val = k := by have hbound := j.isLt; omega
      exact hpar.trans hlast.symm
  have hinj : Function.Injective f := by
    intro j l h
    apply Fin.ext
    have hv := congrArg (fun i : Fin t => (sites i).2.val) h
    rw [hfval,hfval] at hv
    exact hv
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

noncomputable def missing {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (block : Fin B) (hp : HasParity sites block) : Fin k :=
  Classical.choose (exists_missing sites ht block hp)

theorem missing_spec {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (block : Fin B) (hp : HasParity sites block) (i : Fin t) (hb : (sites i).1 = block) :
    (sites i).2.val ≠ (missing sites ht block hp).val :=
  Classical.choose_spec (exists_missing sites ht block hp) i hb

noncomputable def project {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (i : Fin t) : Fin B × Fin (k+1) :=
  if h : (sites i).2.val < k then ((sites i).1,⟨(sites i).2.val,by omega⟩)
  else if hp : (sites i).2.val = k then
    ((sites i).1,(missing sites ht (sites i).1 ⟨i,rfl,hp⟩).castSucc)
  else ((sites i).1,Fin.last k)

theorem project_fst {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k) (i : Fin t) :
    (project sites ht i).1 = (sites i).1 := by
  unfold project
  split_ifs <;> rfl

theorem project_injective {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (hinj : Function.Injective sites) : Function.Injective (project sites ht) := by
  classical
  intro i j h
  have hb : (sites i).1 = (sites j).1 := by
    have hfst := congrArg Prod.fst h
    simpa only [project_fst] using hfst
  have hv := congrArg (fun point : Fin B × Fin (k+1) => point.2.val) h
  apply hinj
  apply Prod.ext hb
  apply Fin.ext
  have hib := (sites i).2.isLt
  have hjb := (sites j).2.isLt
  by_cases hi : (sites i).2.val < k
  · by_cases hj : (sites j).2.val < k
    · simpa only [project,hi,hj,↓reduceDIte] using hv
    · by_cases hpj : (sites j).2.val = k
      · have hm := missing_spec sites ht (sites j).1 ⟨j,rfl,hpj⟩ i hb
        simp only [project,hi,hpj,lt_self_iff_false,↓reduceDIte,Fin.val_castSucc] at hv
        exact (hm hv).elim
      · simp only [project,hi,hj,hpj,↓reduceDIte,Fin.val_last] at hv
        omega
  · by_cases hj : (sites j).2.val < k
    · by_cases hpi : (sites i).2.val = k
      · have hm := missing_spec sites ht (sites i).1 ⟨i,rfl,hpi⟩ j hb.symm
        simp only [project,hj,hpi,lt_self_iff_false,↓reduceDIte,Fin.val_castSucc] at hv
        exact (hm hv.symm).elim
      · simp only [project,hi,hj,hpi,↓reduceDIte,Fin.val_last] at hv
        omega
    · by_cases hpi : (sites i).2.val = k
      · by_cases hpj : (sites j).2.val = k
        · omega
        · have hm := (missing sites ht (sites i).1 ⟨i,rfl,hpi⟩).isLt
          simp only [project,hj,hpi,hpj,lt_self_iff_false,↓reduceDIte,Fin.val_castSucc,Fin.val_last] at hv
          omega
      · by_cases hpj : (sites j).2.val = k
        · have hm := (missing sites ht (sites j).1 ⟨j,rfl,hpj⟩).isLt
          simp only [project,hi,hpi,hpj,lt_self_iff_false,↓reduceDIte,Fin.val_castSucc,Fin.val_last] at hv
          omega
        · omega

end Stochastic.CompletionSites
