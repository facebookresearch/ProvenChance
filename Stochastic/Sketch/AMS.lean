-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.RademacherFamily
public import Stochastic.Statistics.SeededTrials
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! AMS frequency-moment sketches with the actual binary-field generator.
Repeated stream items reuse their key's sign. The implementation keeps one
integer accumulator per row and visits the stream once. Exact frequencies
appear only in specifications and proofs; they are not computed by the
sketch. Integer sums and rational averages avoid floating-point overflow.
-/

namespace Stochastic.AMS

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

abbrev Key := Fin BinaryGenerator.cardinal
abbrev Coefficients := Vector (Fin BinaryGenerator.cardinal) 4

def intSign (bit : Bool) : Int := if bit then 1 else -1

theorem intSign_cast (bit : Bool) : (intSign bit : ℝ) = Rademacher.sign bit := by
  cases bit <;> norm_num [intSign,Rademacher.sign]

def signed (coefficients : Coefficients) (key : Key) : Int :=
  intSign (RademacherFamily.select (BinaryGenerator.index (fun i : Fin 4 => coefficients[i.val]) key))

def coefficients (source : EntropyVector.Words 2) : Coefficients :=
  Vector.ofFn (BinaryGenerator.wordEquiv 2 source)

def keys (rows : Nat) (source : EntropyVector.Words (rows*2)) : Vector Coefficients rows :=
  Vector.ofFn fun row => coefficients (SeededTrials.blockEquiv rows 2 source row)

def step {rows : Nat} (coeffs : Vector Coefficients rows) (state : Vector Int rows)
    (key : Key) : Vector Int rows :=
  Vector.ofFn fun row => state[row.val]+signed coeffs[row.val] key

def streamFrom {rows : Nat} (coeffs : Vector Coefficients rows) (data : List Key)
    (state : Vector Int rows) : Vector Int rows := data.foldl (step coeffs) state

def stream {rows : Nat} (coeffs : Vector Coefficients rows) (data : List Key) : Vector Int rows :=
  streamFrom coeffs data (Vector.replicate rows 0)

theorem streamFrom_row {rows : Nat} (coeffs : Vector Coefficients rows) (data : List Key)
    (state : Vector Int rows) (row : Fin rows) :
    (streamFrom coeffs data state)[row.val] = state[row.val]+(data.map (signed coeffs[row.val])).sum := by
  induction data generalizing state with
  | nil => simp only [streamFrom,List.foldl_nil,List.map_nil,List.sum_nil,add_zero]
  | cons key data ih =>
    simp only [streamFrom,List.foldl_cons] at *
    rw [ih]
    simp only [step,Vector.getElem_ofFn,List.map_cons,List.sum_cons]
    ring

theorem stream_row {rows : Nat} (coeffs : Vector Coefficients rows) (data : List Key)
    (row : Fin rows) :
    (stream coeffs data)[row.val] = (data.map (signed coeffs[row.val])).sum := by
  rw [stream,streamFrom_row]
  simp only [Vector.getElem_replicate,zero_add]

def projection (data : List Key) (source : EntropyVector.Words 2) : Int :=
  (data.map (signed (coefficients source))).sum

theorem signed_cast (source : EntropyVector.Words 2) (key : Key) :
    (signed (coefficients source) key : ℝ) = RademacherFamily.sign key source := by
  simp only [signed,coefficients,Vector.getElem_ofFn,intSign_cast]
  rfl

noncomputable def frequency (data : List Key) (key : Key) : ℝ := data.count key

noncomputable def target (data : List Key) : ℝ := ∑ key : Key, frequency data key^2

theorem count_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (data : List ι) (f : ι → ℝ) :
    (∑ key : ι, (data.count key : ℝ)*f key) = (data.map f).sum := by
  induction data with
  | nil => simp
  | cons head data ih =>
    have hc (key : ι) : ((head::data).count key : ℝ) =
        (if key = head then 1 else 0)+(data.count key : ℝ) := by
      by_cases hk : key = head
      · subst key; simp [add_comm]
      · simp [hk,Ne.symm hk]
    simp_rw [hc,add_mul]
    rw [Finset.sum_add_distrib,ih]
    simp

theorem projection_cast (data : List Key) (source : EntropyVector.Words 2) :
    (projection data source : ℝ) = ∑ key : Key, frequency data key*RademacherFamily.sign key source := by
  unfold frequency
  rw [count_sum]
  simp only [projection,Int.cast_list_sum,List.map_map,Function.comp_def,signed_cast]

theorem streaming_projection (rows : Nat) (data : List Key)
    (source : EntropyVector.Words (rows*2)) (row : Fin rows) :
    (stream (keys rows source) data)[row.val] =
      projection data (SeededTrials.blockEquiv rows 2 source row) := by
  rw [stream_row]
  simp only [keys,Vector.getElem_ofFn,projection]

def fromAccumulators {rows : Nat} (values : Vector Int rows) : ℚ :=
  (∑ row : Fin rows, (values[row.val] : ℚ)^2)/(rows : ℚ)

def estimate (rows : Nat) (data : List Key) (source : EntropyVector.Words (rows*2)) : ℚ :=
  fromAccumulators (stream (keys rows source) data)

noncomputable def squaredProjection (data : List Key) (source : EntropyVector.Words 2) : ℝ :=
  (projection data source : ℝ)^2

theorem projection_measurable (data : List Key) :
    Measurable (fun source : EntropyVector.Words 2 => (projection data source : ℝ)) := by
  simp_rw [projection_cast]
  exact Finset.measurable_sum _ (fun key _ =>
    (RademacherFamily.sign_measurable key).const_mul _)

theorem projection_memLp (data : List Key) (k : Nat) :
    MemLp (fun source : EntropyVector.Words 2 => (projection data source : ℝ)) k
      (EntropyVector.seedProgram 2).law.toMeasure := by
  simp_rw [projection_cast]
  exact memLp_finsetSum _ (fun key _ => (RademacherFamily.sign_memLp key k).const_mul _)

/-- The actual seeded sketch is unbiased for the second frequency moment,
including repeated keys and the empty stream. -/
theorem unbiased (data : List Key) :
    (∫ source, squaredProjection data source ∂(EntropyVector.seedProgram 2).law.toMeasure) = target data := by
  simp only [squaredProjection,projection_cast]
  exact RademacherFamily.second_moment (n := BinaryGenerator.cardinal) le_rfl (frequency data)

theorem projection_fourth (data : List Key) :
    (∫ source, (projection data source : ℝ)^4 ∂(EntropyVector.seedProgram 2).law.toMeasure) =
      3*(target data)^2-2*∑ key : Key, frequency data key^4 := by
  simp only [projection_cast]
  exact RademacherFamily.fourth_moment (n := BinaryGenerator.cardinal) le_rfl (frequency data)

end Stochastic.AMS
