-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchHash
public import Stochastic.Sketch.CountSketchKernel
@[expose] public section
namespace Stochastic.CountSketch
open scoped BigOperators

abbrev Update := Key × Int

def frequency (query : Key) : List Update → Int
  | [] => 0
  | (key,weight)::rest => (if key=query then weight else 0)+frequency query rest

def nativeSymbol (b : Nat) (values : Coefficients) (key : Key) : Fin (2^b) × Fin 2 :=
  finProdFinEquiv.symm ⟨(nativeHash values key).val%(2^b*2),
    Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos b) (by decide))⟩

theorem nativeSymbol_eq (b : Nat) (source : EntropyVector.Words 2) (key : Key) :
    nativeSymbol b (AMS.coefficients source) key=symbol b (BinaryGenerator.seededIndex source key) := by
  apply finProdFinEquiv.injective
  simp only [nativeSymbol,symbol,symbolEquiv,Equiv.trans_apply,Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [finCongr_apply,Fin.val_cast,HashBucket.lowTicket_value,nativeHash_eq,pow_succ]

def nativeSign (b : Nat) (values : Coefficients) (key : Key) : Int :=
  if (nativeSymbol b values key).2.val=0 then 1 else -1

theorem nativeSign_cast (b : Nat) (source : EntropyVector.Words 2) (key : Key) :
    (nativeSign b (AMS.coefficients source) key : ℝ)=signed b (BinaryGenerator.seededIndex source key) := by
  rw [nativeSign,nativeSymbol_eq]
  simp only [signed,digitSign]
  split <;> norm_num

def bucketSum (b : Nat) (values : Coefficients) (k : Fin (2^b)) : List Update → Int
  | [] => 0
  | (key,weight)::rest =>
    (if (nativeSymbol b values key).1=k then weight*nativeSign b values key else 0)+bucketSum b values k rest

def update (b : Nat) (values : Coefficients) (bins : Vector Int (2^b)) (entry : Update) :
    Vector Int (2^b) :=
  let ticket := nativeSymbol b values entry.1
  let sign : Int := if ticket.2.val=0 then 1 else -1
  bins.set ticket.1.val (bins[ticket.1.val]+entry.2*sign)

def accumulate (b : Nat) (values : Coefficients) : Vector Int (2^b) → List Update → Vector Int (2^b)
  | bins,[] => bins
  | bins,entry::rest => accumulate b values (update b values bins entry) rest

theorem update_entry (b : Nat) (values : Coefficients) (bins : Vector Int (2^b))
    (entry : Update) (k : Fin (2^b)) :
    (update b values bins entry)[k.val] = bins[k.val]+
      (if (nativeSymbol b values entry.1).1=k then entry.2*nativeSign b values entry.1 else 0) := by
  by_cases h : (nativeSymbol b values entry.1).1=k
  · simp [update,h,nativeSign]
  · have hv : (nativeSymbol b values entry.1).1.val ≠ k.val := fun heq => h (Fin.ext heq)
    simp [update,h,hv]

theorem accumulate_entry (b : Nat) (values : Coefficients) (bins : Vector Int (2^b))
    (entries : List Update) (k : Fin (2^b)) :
    (accumulate b values bins entries)[k.val]=bins[k.val]+bucketSum b values k entries := by
  induction entries generalizing bins with
  | nil => simp [accumulate,bucketSum]
  | cons head rest ih =>
    rw [accumulate,ih,update_entry]
    simp only [bucketSum]
    ring

structure Row (b : Nat) where
  key : Coefficients
  bins : Vector Int (2^b)

def build (b : Nat) (source : EntropyVector.Words 2) (entries : List Update) : Row b :=
  let values := AMS.coefficients source
  ⟨values,accumulate b values (Vector.replicate (2^b) 0) entries⟩

def query {b : Nat} (row : Row b) (key : Key) : Int :=
  let ticket := nativeSymbol b row.key key
  let sign : Int := if ticket.2.val=0 then 1 else -1
  sign*row.bins[ticket.1.val]

theorem query_build (b : Nat) (source : EntropyVector.Words 2) (entries : List Update) (key : Key) :
    query (build b source entries) key =
      nativeSign b (AMS.coefficients source) key*
        bucketSum b (AMS.coefficients source) (nativeSymbol b (AMS.coefficients source) key).1 entries := by
  simp only [query,build,accumulate_entry,Vector.getElem_replicate,zero_add,nativeSign]
  with_unfolding_all rfl

end Stochastic.CountSketch
