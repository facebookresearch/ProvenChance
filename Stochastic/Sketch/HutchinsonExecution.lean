-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.HutchinsonAnalysis
public import Stochastic.Sketch.AMS
@[expose] public section
namespace Stochastic.Hutchinson
open scoped BigOperators

/-- A runnable rational linear operator with its proved matrix semantics.
The probe calls `apply` once. The matrix is used only in specifications. -/
structure Operator (n : Nat) where
  apply : Vector ℚ n → Vector ℚ n
  matrix : Matrix (Fin n) (Fin n) ℚ
  apply_eq : ∀ (v : Vector ℚ n) (i : Fin n),
    (apply v)[i.val] = ∑ j : Fin n, matrix i j*v[j.val]

def Operator.dense {n : Nat} (A : Matrix (Fin n) (Fin n) ℚ) : Operator n where
  apply v := Vector.ofFn fun i => ∑ j : Fin n, A i j*v[j.val]
  matrix := A
  apply_eq v i := by simp only [Vector.getElem_ofFn]

def sparseDot {n : Nat} (row : List (Fin n × ℚ)) (v : Vector ℚ n) : ℚ :=
  (row.map fun entry => entry.2*v[entry.1.val]).sum

def sparseEntry {n : Nat} (row : List (Fin n × ℚ)) (j : Fin n) : ℚ :=
  (row.map fun entry => if entry.1=j then entry.2 else 0).sum

theorem sparseDot_eq {n : Nat} (row : List (Fin n × ℚ)) (v : Vector ℚ n) :
    sparseDot row v = ∑ j : Fin n, sparseEntry row j*v[j.val] := by
  induction row with
  | nil => simp [sparseDot,sparseEntry]
  | cons head row ih =>
    simp only [sparseDot,sparseEntry,List.map_cons,List.sum_cons] at *
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,← ih]
    simp [ite_mul,eq_comm]

/-- Sparse rows permit duplicate entries and zeros; their exact contributions
are added. No dense matrix is evaluated by the executable operator. -/
def Operator.sparse {n : Nat} (rows : Vector (List (Fin n × ℚ)) n) : Operator n where
  apply v := Vector.ofFn fun i => sparseDot rows[i.val] v
  matrix i j := sparseEntry rows[i.val] j
  apply_eq v i := by
    simp only [Vector.getElem_ofFn]
    exact sparseDot_eq _ _

def signsFromKey {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (coefficients : AMS.Coefficients) : Vector ℚ n :=
  Vector.ofFn fun i => (AMS.signed coefficients (Fin.castLE hn i) : ℚ)

theorem signsFromKey_cast {n : Nat} (hn : n ≤ BinaryGenerator.cardinal)
    (source : EntropyVector.Words 2) (i : Fin n) :
    ((signsFromKey hn (AMS.coefficients source))[i.val] : ℝ) =
      RademacherFamily.signs hn i source := by
  simp only [signsFromKey,Vector.getElem_ofFn,Rat.cast_intCast,AMS.signed_cast]
  rfl

def probe {n : Nat} (operator : Operator n) (v : Vector ℚ n) : ℚ :=
  let result := operator.apply v
  ∑ i : Fin n, v[i.val]*result[i.val]

def sample {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (operator : Operator n)
    (source : EntropyVector.Words 2) : ℚ :=
  probe operator (signsFromKey hn (AMS.coefficients source))

noncomputable def Operator.realMatrix {n : Nat} (operator : Operator n) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (operator.matrix i j : ℝ)

theorem sample_cast {n : Nat} (hn : n ≤ BinaryGenerator.cardinal) (operator : Operator n)
    (source : EntropyVector.Words 2) :
    (sample hn operator source : ℝ) = nativeValue hn operator.realMatrix source := by
  unfold sample probe
  simp_rw [operator.apply_eq]
  push_cast
  simp_rw [signsFromKey_cast]
  unfold nativeValue quadratic Operator.realMatrix
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Stochastic.Hutchinson
