-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchConcentration
@[expose] public section
namespace Stochastic.CountSketch

def Row.empty (b : Nat) (source : EntropyVector.Words 2) : Row b :=
  ⟨AMS.coefficients source,Vector.replicate (2^b) 0⟩

def Row.push {b : Nat} (row : Row b) (entry : Update) : Row b :=
  ⟨row.key,update b row.key row.bins entry⟩

def Row.run {b : Nat} (row : Row b) (entries : List Update) : Row b :=
  ⟨row.key,accumulate b row.key row.bins entries⟩

theorem Row.run_cons {b : Nat} (row : Row b) (entry : Update) (rest : List Update) :
    row.run (entry::rest) = (row.push entry).run rest := rfl

theorem Row.query_run {b : Nat} (row : Row b) (entries : List Update) (key : Key) :
    query (row.run entries) key =
      query row key+nativeSign b row.key key*bucketSum b row.key (nativeSymbol b row.key key).1 entries := by
  simp only [query,Row.run,accumulate_entry,nativeSign,mul_add]
  with_unfolding_all rfl

theorem build_eq_run (b : Nat) (source : EntropyVector.Words 2) (entries : List Update) :
    build b source entries = (Row.empty b source).run entries := rfl

def initializeRows (rows b : Nat) (source : EntropyVector.Words (rows*2)) : Vector (Row b) rows :=
  Vector.ofFn fun row => Row.empty b (SeededTrials.blockEquiv rows 2 source row)

def pushRows {rows b : Nat} (sketches : Vector (Row b) rows) (entry : Update) : Vector (Row b) rows :=
  sketches.map fun row => row.push entry

def runRows {rows b : Nat} : Vector (Row b) rows → List Update → Vector (Row b) rows
  | sketches,[] => sketches
  | sketches,entry::rest => runRows (pushRows sketches entry) rest

theorem runRows_entry {rows b : Nat} (sketches : Vector (Row b) rows) (entries : List Update)
    (row : Fin rows) : (runRows sketches entries)[row.val] = sketches[row.val].run entries := by
  induction entries generalizing sketches with
  | nil => rfl
  | cons head rest ih =>
    rw [runRows,ih]
    simp only [pushRows,Vector.getElem_map,Row.run_cons]

theorem streaming_eq_buildRows (rows b : Nat) (source : EntropyVector.Words (rows*2))
    (entries : List Update) : runRows (initializeRows rows b source) entries = buildRows rows b source entries := by
  apply Vector.ext
  intro index hi
  rw [runRows_entry _ _ ⟨index,hi⟩]
  simp only [initializeRows,buildRows,Vector.getElem_ofFn,build_eq_run]

end Stochastic.CountSketch
