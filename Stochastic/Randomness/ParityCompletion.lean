-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.FinitePolynomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! A parity-completed word block. Any at most `k` coordinates will retain
the complete uniform word law. The coordinate-change proof uses an
involution in a group of characteristic two; the extra cancellation word
is a separate source coordinate. -/

namespace Stochastic.ParityCompletion

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

def total {k : Nat} (values : Fin (k+1) → G) : G := ∑ i : Fin k, values i.castSucc

def swap {k : Nat} (j : Fin k) (values : Fin (k+1) → G) : Fin (k+1) → G :=
  Function.update values j.castSucc (total values)

theorem prefix_swap {k : Nat} (j : Fin k) (values : Fin (k+1) → G) :
    (fun i : Fin k => swap j values i.castSucc) =
      Function.update (fun i : Fin k => values i.castSucc) j (total values) := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [swap,Function.update_self]
  · have hc : i.castSucc ≠ j.castSucc := fun he => h ((Fin.castSucc_injective k) he)
    simp only [swap,Function.update_of_ne hc,Function.update_of_ne h]

theorem total_swap (hself : ∀ x : G, x+x = 0) {k : Nat}
    (j : Fin k) (values : Fin (k+1) → G) : total (swap j values) = values j.castSucc := by
  classical
  let rest := ∑ i ∈ (Finset.univ : Finset (Fin k)) \ {j}, values i.castSucc
  have hs : total values = values j.castSucc+rest := by
    have h := Finset.sum_update_of_mem (Finset.mem_univ j)
      (fun i : Fin k => values i.castSucc) (values j.castSucc)
    simpa only [Function.update_eq_self,total] using h
  unfold total
  rw [prefix_swap,Finset.sum_update_of_mem (Finset.mem_univ j),hs]
  change (values j.castSucc+rest)+rest = values j.castSucc
  rw [add_assoc,hself,add_zero]

theorem swap_involutive (hself : ∀ x : G, x+x = 0) {k : Nat} (j : Fin k) :
    Function.Involutive (swap j : (Fin (k+1) → G) → Fin (k+1) → G) := by
  intro values
  funext i
  by_cases hi : i = j.castSucc
  · subst i
    rw [swap,Function.update_self,total_swap hself]
  · simp only [swap,Function.update_of_ne hi]

def swapEquiv (hself : ∀ x : G, x+x = 0) {k : Nat} (j : Fin k) :
    (Fin (k+1) → G) ≃ (Fin (k+1) → G) :=
  ⟨swap j,swap j,swap_involutive hself j,swap_involutive hself j⟩

def codeSwapEquiv {q k : Nat} (encoding : Fin q ≃ G) (hself : ∀ x : G, x+x = 0) (j : Fin k) :
    (Fin (k+1) → Fin q) ≃ (Fin (k+1) → Fin q) :=
  (Equiv.piCongrRight (fun _ : Fin (k+1) => encoding)).trans
    ((swapEquiv hself j).trans (Equiv.piCongrRight (fun _ : Fin (k+1) => encoding)).symm)

theorem codeSwap_apply {q k : Nat} (encoding : Fin q ≃ G) (hself : ∀ x : G, x+x = 0)
    (j : Fin k) (values : Fin (k+1) → Fin q) (i : Fin (k+1)) :
    codeSwapEquiv encoding hself j values i =
      encoding.symm (swap j (fun l => encoding (values l)) i) := rfl

theorem codeSwap_same {q k : Nat} (encoding : Fin q ≃ G) (hself : ∀ x : G, x+x = 0)
    (j : Fin k) (values : Fin (k+1) → Fin q) :
    codeSwapEquiv encoding hself j values j.castSucc =
      encoding.symm (total (fun l => encoding (values l))) := by
  rw [codeSwap_apply,swap,Function.update_self]

theorem codeSwap_other {q k : Nat} (encoding : Fin q ≃ G) (hself : ∀ x : G, x+x = 0)
    (j : Fin k) (values : Fin (k+1) → Fin q) (i : Fin (k+1)) (hi : i ≠ j.castSucc) :
    codeSwapEquiv encoding hself j values i = values i := by
  rw [codeSwap_apply,swap,Function.update_of_ne hi,Equiv.symm_apply_apply]

theorem codeSwap_law {q k : Nat} (encoding : Fin q ≃ G) (hself : ∀ x : G, x+x = 0)
    (hq : 0 < q) (j : Fin k) :
    (FinitePolynomial.seedProgram q hq (k+1)).law.map (codeSwapEquiv encoding hself j) =
      (FinitePolynomial.seedProgram q hq (k+1)).law := by
  ext values
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [FinitePolynomial.seed_mass]

def complete {q k : Nat} (encoding : Fin q ≃ G) (values : Fin (k+1) → Fin q)
    (i : Fin (k+2)) : Fin q :=
  if h : i.val < k then values ⟨i.val,by omega⟩
  else if i.val = k then encoding.symm (total (fun l => encoding (values l)))
  else values (Fin.last k)

theorem complete_prefix {q k : Nat} (encoding : Fin q ≃ G) (values : Fin (k+1) → Fin q)
    (i : Fin k) : complete encoding values ⟨i.val,by omega⟩ = values i.castSucc := by
  simp only [complete,i.isLt,↓reduceDIte]
  exact congrArg values (Fin.ext rfl)

theorem complete_parity {q k : Nat} (encoding : Fin q ≃ G) (values : Fin (k+1) → Fin q) :
    complete encoding values ⟨k,by omega⟩ = encoding.symm (total (fun l => encoding (values l))) := by
  simp only [complete,lt_self_iff_false,↓reduceDIte,↓reduceIte]

theorem complete_extra {q k : Nat} (encoding : Fin q ≃ G) (values : Fin (k+1) → Fin q) :
    complete encoding values (Fin.last (k+1)) = values (Fin.last k) := by
  have h0 : ¬ (k+1 < k) := by omega
  have h1 : ¬ (k+1 = k) := by omega
  simp only [complete,Fin.val_last,h0,h1,↓reduceDIte,↓reduceIte]

end Stochastic.ParityCompletion
