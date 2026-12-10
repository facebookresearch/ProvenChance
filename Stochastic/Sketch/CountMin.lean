-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountMinHash
@[expose] public section
namespace Stochastic.CountMin

abbrev Update := Key × Nat

def frequency (query : Key) : List Update → Nat
  | [] => 0
  | (key,weight)::rest => (if key=query then weight else 0)+frequency query rest

def mass : List Update → Nat
  | [] => 0
  | (_,weight)::rest => weight+mass rest

def bucketCount (b : Nat) (values : Coefficients) (k : Fin (2^b)) : List Update → Nat
  | [] => 0
  | (key,weight)::rest =>
    (if nativeBucket b values key=k then weight else 0)+bucketCount b values k rest

def update (b : Nat) (values : Coefficients) (bins : Vector Nat (2^b)) (entry : Update) :
    Vector Nat (2^b) :=
  let index := nativeBucket b values entry.1
  bins.set index.val (bins[index.val]+entry.2)

def accumulate (b : Nat) (values : Coefficients) : Vector Nat (2^b) → List Update → Vector Nat (2^b)
  | bins,[] => bins
  | bins,entry::rest => accumulate b values (update b values bins entry) rest

theorem update_entry (b : Nat) (values : Coefficients) (bins : Vector Nat (2^b))
    (entry : Update) (k : Fin (2^b)) :
    (update b values bins entry)[k.val] =
      bins[k.val]+(if nativeBucket b values entry.1=k then entry.2 else 0) := by
  by_cases h : nativeBucket b values entry.1=k
  · simp [update,h]
  · have hv : (nativeBucket b values entry.1).val ≠ k.val :=
      fun heq => h (Fin.ext heq)
    simp [update,h,hv]

theorem accumulate_entry (b : Nat) (values : Coefficients) (bins : Vector Nat (2^b))
    (entries : List Update) (k : Fin (2^b)) :
    (accumulate b values bins entries)[k.val] = bins[k.val]+bucketCount b values k entries := by
  induction entries generalizing bins with
  | nil => simp [accumulate,bucketCount]
  | cons head rest ih =>
    rw [accumulate,ih,update_entry]
    simp only [bucketCount]
    omega

structure Row (b : Nat) where
  key : Coefficients
  bins : Vector Nat (2^b)

def build (b : Nat) (source : EntropyVector.Words 1) (entries : List Update) : Row b :=
  let values := coefficients source
  ⟨values,accumulate b values (Vector.replicate (2^b) 0) entries⟩

def query {b : Nat} (row : Row b) (key : Key) : Nat :=
  row.bins[(nativeBucket b row.key key).val]

theorem query_build (b : Nat) (source : EntropyVector.Words 1)
    (entries : List Update) (key : Key) :
    query (build b source entries) key =
      bucketCount b (coefficients source) (nativeBucket b (coefficients source) key) entries := by
  simp only [query,build,accumulate_entry,Vector.getElem_replicate,Nat.zero_add]

theorem frequency_le_mass (key : Key) (entries : List Update) : frequency key entries ≤ mass entries := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    simp only [frequency,mass]
    split <;> omega

theorem no_underestimate (b : Nat) (source : EntropyVector.Words 1)
    (entries : List Update) (key : Key) :
    frequency key entries ≤ query (build b source entries) key := by
  rw [query_build]
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    simp only [frequency,bucketCount]
    by_cases h : head.1=key
    · simp only [h,↓reduceIte]
      exact Nat.add_le_add_left ih head.2
    · simp only [h,↓reduceIte,Nat.zero_add]
      exact ih.trans (Nat.le_add_left _ _)

end Stochastic.CountMin
