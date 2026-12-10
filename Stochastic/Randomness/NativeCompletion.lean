-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.CompletionLaw
public import Stochastic.Randomness.BinaryGenerator

@[expose] public section

/-! Native XOR completion of complete uniformly sourced 32-bit words.
This family spends `k+1` source words per block and produces `k+2` rounding
words. It is a general-`k` counterexample family, rather than the short-key
polynomial family used by the one-word pairwise counterexample. -/

namespace Stochastic.NativeCompletion

open BinaryField
open scoped BigOperators

theorem foldXor_encoding (words : List Word) (initial : Word) :
    encode (words.foldl (fun acc word => acc ^^^ word) initial) =
      encode initial+(words.map encode).sum := by
  induction words generalizing initial with
  | nil => simp only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
  | cons word words ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih,encode_xor,add_assoc]

theorem sum_encoding {n : Nat} (words : Fin n → Word) :
    ((List.ofFn words).map encode).sum = ∑ i : Fin n, encode (words i) := by
  induction n with
  | zero => simp only [List.ofFn_zero,List.map_nil,List.sum_nil,Fin.sum_univ_zero]
  | succ n ih =>
    simp only [List.ofFn_succ,List.map_cons,List.sum_cons,Fin.sum_univ_succ,ih]

def xorSum {k : Nat} (values : Fin k → Fin BinaryGenerator.cardinal) : Fin BinaryGenerator.cardinal :=
  ((List.ofFn (fun i => BitVec.ofFin (values i))).foldl (fun acc word => acc ^^^ word) (0#32)).toFin

theorem encoding_apply (value : Fin BinaryGenerator.cardinal) :
    BinaryGenerator.fieldEncoding value = encode (BitVec.ofFin value) := rfl

theorem xorSum_encoding {k : Nat} (values : Fin k → Fin BinaryGenerator.cardinal) :
    BinaryGenerator.fieldEncoding (xorSum values) = ∑ i : Fin k, BinaryGenerator.fieldEncoding (values i) := by
  simp only [encoding_apply,xorSum,BitVec.ofFin_toFin]
  rw [foldXor_encoding,encode_zero,zero_add,sum_encoding]

def code {k : Nat} (values : Fin (k+1) → Fin BinaryGenerator.cardinal) (i : Fin (k+2)) :
    Fin BinaryGenerator.cardinal :=
  if h : i.val < k then values ⟨i.val,by omega⟩
  else if i.val = k then xorSum (fun j : Fin k => values j.castSucc)
  else values (Fin.last k)

theorem code_eq_complete {k : Nat} (values : Fin (k+1) → Fin BinaryGenerator.cardinal) (i : Fin (k+2)) :
    code values i = ParityCompletion.complete BinaryGenerator.fieldEncoding values i := by
  unfold code ParityCompletion.complete
  split_ifs
  · rfl
  · apply BinaryGenerator.fieldEncoding.injective
    rw [Equiv.apply_symm_apply]
    exact xorSum_encoding _
  · rfl

def observe {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2))
    (values : Fin (B*(k+1)) → Fin BinaryGenerator.cardinal) : Fin t → Fin BinaryGenerator.cardinal :=
  fun i => code (CompletionLaw.reshape B k BinaryGenerator.cardinal values (sites i).1) (sites i).2

theorem observe_eq {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) :
    observe sites = CompletionLaw.observe BinaryGenerator.fieldEncoding sites := by
  funext values i
  exact code_eq_complete _ _

theorem tuple_law {B k t : Nat} (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k)
    (hinj : Function.Injective sites) :
    (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive (B*(k+1))).law.map
      (observe sites) =
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law := by
  rw [observe_eq]
  exact CompletionLaw.tuple_law BinaryGenerator.fieldEncoding (fun x => CharTwo.add_self_eq_zero x)
    sites ht hinj BinaryGenerator.cardinal_positive

def coefficients {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    Fin (B*(k+1)) → Fin BinaryGenerator.cardinal :=
  fun i => BinaryGenerator.wordEquiv n source (Fin.castLE bound i)

theorem coefficients_law {B k n : Nat} (bound : B*(k+1) ≤ n*2) :
    (EntropyVector.seedProgram n).law.map (coefficients bound) =
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive (B*(k+1))).law := by
  let projection : (Fin (n*2) → Fin BinaryGenerator.cardinal) → Fin (B*(k+1)) → Fin BinaryGenerator.cardinal :=
    fun values i => values (Fin.castLE bound i)
  have h := congrArg (fun law : PMF (Fin (n*2) → Fin BinaryGenerator.cardinal) => law.map projection)
    (BinaryGenerator.coefficient_law n)
  have hp := FinitePolynomial.uniform_projection_law BinaryGenerator.cardinal_positive
    (⟨Fin.castLE bound,Fin.castLE_injective bound⟩ : Fin (B*(k+1)) ↪ Fin (n*2))
  unfold coefficients
  simpa only [PMF.map_comp,Function.comp_def,projection] using h.trans hp

def tuple {B k t n : Nat} (bound : B*(k+1) ≤ n*2) (sites : Fin t → Fin B × Fin (k+2))
    (source : EntropyVector.Words n) : Fin t → Fin BinaryGenerator.cardinal :=
  observe sites (coefficients bound source)

theorem seeded_tuple_law {B k t n : Nat} (bound : B*(k+1) ≤ n*2)
    (sites : Fin t → Fin B × Fin (k+2)) (ht : t ≤ k) (hinj : Function.Injective sites) :
    (EntropyVector.seedProgram n).law.map (tuple bound sites) =
      (FinitePolynomial.seedProgram BinaryGenerator.cardinal BinaryGenerator.cardinal_positive t).law := by
  have h := congrArg (fun law : PMF (Fin (B*(k+1)) → Fin BinaryGenerator.cardinal) => law.map (observe sites))
    (coefficients_law bound)
  unfold tuple
  simpa only [PMF.map_comp,Function.comp_def] using h.trans (tuple_law sites ht hinj)

end Stochastic.NativeCompletion
