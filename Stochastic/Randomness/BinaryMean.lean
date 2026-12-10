-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountMinHash
public import Stochastic.Randomness.Pairwise
@[expose] public section
namespace Stochastic.BinaryMean
open scoped BigOperators

def counters (b n : Nat) (hn : n ≤ BinaryGenerator.cardinal) (source : EntropyVector.Words 1) :
    Fin n → Fin (2^b) := fun i => CountMin.bucket b (Fin.castLE hn i) source

def foldBuckets {α : Type*} (b : Nat) (ops : MeanOps α) (data : Fin (2^b) → α)
    (values : CountMin.Coefficients) : (n k : Nat) → k+n ≤ BinaryGenerator.cardinal → α → α
  | 0,_k,_hk,initial => initial
  | n+1,k,hk,initial => foldBuckets b ops data values n (k+1) (by omega)
      (ops.add initial (data (CountMin.nativeBucket b values ⟨k,by omega⟩)))

theorem foldBuckets_eq {α : Type*} (b : Nat) (ops : MeanOps α) (data : Fin (2^b) → α)
    (source : EntropyVector.Words 1) (n k : Nat) (hk : k+n ≤ BinaryGenerator.cardinal) (initial : α) :
    foldBuckets b ops data (CountMin.coefficients source) n k hk initial=
      Program.foldValues (fun total i => ops.add total (data i)) n initial
        (fun i => CountMin.bucket b ⟨k+i.val,by omega⟩ source) := by
  induction n generalizing k initial with
  | zero => rfl
  | succ n ih =>
      simp only [foldBuckets,Program.foldValues,CountMin.nativeBucket_eq]
      rw [ih]
      congr 1
      funext i
      congr 2
      simp only [Fin.val_succ]
      omega

def evaluate {α : Type*} (b : Nat) (ops : MeanOps α) (n : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (data : Fin (2^b) → α) (source : EntropyVector.Words 1) : α :=
  let values := CountMin.coefficients source
  ops.divideByNat (foldBuckets b ops data values n 0 (by simpa only [Nat.zero_add] using hn) ops.zero) n

theorem evaluate_eq {α : Type*} (b : Nat) (ops : MeanOps α) (n : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (data : Fin (2^b) → α) (source : EntropyVector.Words 1) :
    evaluate b ops n hn data source=ops.divideByNat
      (Program.foldValues (fun total i => ops.add total (data i)) n ops.zero (counters b n hn source)) n := by
  dsimp only [evaluate]
  rw [foldBuckets_eq]
  simp only [Nat.zero_add]
  rfl

theorem evaluate_real (b n : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (data : Fin (2^b) → ℝ) (source : EntropyVector.Words 1) :
    evaluate b MeanOps.real n hn data source=average data (counters b n hn source) := by
  simp only [evaluate_eq,MeanOps.real,foldValues_sum,zero_add,average]

theorem evaluate_hom {α β : Type*} (b : Nat) (ops : MeanOps α) (target : MeanOps β)
    (f : α → β) (hom : MeanOps.Hom ops target f) (n : Nat) (hn : n ≤ BinaryGenerator.cardinal)
    (data : Fin (2^b) → α) (source : EntropyVector.Words 1) :
    f (evaluate b ops n hn data source)=evaluate b target n hn (f ∘ data) source := by
  rw [evaluate_eq,evaluate_eq,hom.map_divide,
    PairwiseGenerator.foldValues_hom ops target f hom,hom.map_zero]
  rfl

end Stochastic.BinaryMean
