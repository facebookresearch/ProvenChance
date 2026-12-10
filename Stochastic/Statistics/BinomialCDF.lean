-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.DiscreteCalibration
public import Init.Data.Vector.Lemmas

@[expose] public section

namespace Stochastic.BinomialCDF

/-- The lower binomial tail recurrence. This definition is a specification;
native evaluation uses materialized rows rather than recursive branching. -/
def recurrence {R : Type*} [Ring R] : Nat → Nat → R → R
  | 0, _, _ => 1
  | n+1, 0, p => (1-p)*recurrence n 0 p
  | n+1, s+1, p => (1-p)*recurrence n (s+1) p + p*recurrence n s p

theorem recurrence_zero {R : Type*} [Ring R] (n s : Nat) : recurrence n s (0 : R) = 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => cases s <;> simp only [recurrence, ih, sub_zero, one_mul, zero_mul, add_zero]

theorem recurrence_one {R : Type*} [Ring R] (n s : Nat) :
    recurrence n s (1 : R) = if n ≤ s then 1 else 0 := by
  induction n generalizing s with
  | zero => simp only [recurrence, Nat.zero_le, ↓reduceIte]
  | succ n ih =>
      cases s with
      | zero =>
          have hn : ¬ n+1 ≤ 0 := by omega
          simp only [recurrence, sub_self, zero_mul, hn, ↓reduceIte]
      | succ s => simp only [recurrence, sub_self, zero_mul, one_mul, zero_add, ih, Nat.succ_le_succ_iff]

theorem recurrence_bounds (n s : Nat) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ recurrence n s p ∧ recurrence n s p ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [recurrence, le_refl, zero_le_one, and_self]
  | succ n ih =>
      cases s with
      | zero =>
          rw [recurrence]
          have h := ih 0
          refine ⟨mul_nonneg (by linarith) h.1, ?_⟩
          have hm := mul_le_mul_of_nonneg_left h.2 (by linarith : 0 ≤ 1-p)
          nlinarith
      | succ s =>
          rw [recurrence]
          have hA := ih (s+1)
          have hB := ih s
          refine ⟨add_nonneg (mul_nonneg (by linarith) hA.1) (mul_nonneg hp hB.1), ?_⟩
          have h1 := mul_le_mul_of_nonneg_left hA.2 (by linarith : 0 ≤ 1-p)
          have h2 := mul_le_mul_of_nonneg_left hB.2 hp
          nlinarith

theorem recurrence_monotone_score (n : Nat) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Monotone (fun s => recurrence n s p) := by
  induction n with
  | zero => intro s t _; rfl
  | succ n ih =>
      apply monotone_nat_of_le_succ
      intro s
      cases s with
      | zero =>
          simp only [recurrence]
          have h1 := mul_le_mul_of_nonneg_left (ih (by omega : 0 ≤ 1))
            (by linarith : 0 ≤ 1-p)
          have h2 := mul_nonneg hp (recurrence_bounds n 0 p hp hp1).1
          linarith
      | succ s =>
          rw [recurrence, recurrence]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (ih (by omega : s+1 ≤ s+2)) (by linarith))
            (mul_le_mul_of_nonneg_left (ih (by omega : s ≤ s+1)) hp)

/-- The binomial lower tail decreases with the true failure probability.
The proof uses positive mixtures and score monotonicity, not differentiation. -/
theorem recurrence_antitone (n s : Nat) {p q : ℝ}
    (hp : 0 ≤ p) (hq1 : q ≤ 1) (hpq : p ≤ q) : recurrence n s q ≤ recurrence n s p := by
  have hq : 0 ≤ q := hp.trans hpq
  have hp1 : p ≤ 1 := hpq.trans hq1
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      cases s with
      | zero =>
          rw [recurrence, recurrence]
          exact mul_le_mul (by linarith) (ih 0)
            (recurrence_bounds n 0 q hq hq1).1 (by linarith)
      | succ s =>
          rw [recurrence, recurrence]
          calc
            (1-q)*recurrence n (s+1) q + q*recurrence n s q ≤
                (1-q)*recurrence n (s+1) p + q*recurrence n s p :=
              add_le_add (mul_le_mul_of_nonneg_left (ih (s+1)) (by linarith))
                (mul_le_mul_of_nonneg_left (ih s) hq)
            _ ≤ (1-p)*recurrence n (s+1) p + p*recurrence n s p := by
              have hm := recurrence_monotone_score n p hp hp1 (by omega : s ≤ s+1)
              have ht := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hm)
              nlinarith

theorem recurrence_rat_cast (n s : Nat) (p : ℚ) :
    ((recurrence n s p : ℚ) : ℝ) = recurrence n s (p : ℝ) := by
  induction n generalizing s with
  | zero => simp only [recurrence, Rat.cast_one]
  | succ n ih =>
      cases s <;> simp only [recurrence, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_add, ih]

def nextRow (p : ℚ) (s : Nat) (row : Vector ℚ (s+1)) : Vector ℚ (s+1) :=
  Vector.ofFn fun i =>
    if i.val = 0 then (1-p)*row[0]
    else (1-p)*row[i.val] + p*row[i.val-1]'(by omega)

def row : Nat → (s : Nat) → ℚ → Vector ℚ (s+1)
  | 0, s, _ => Vector.replicate (s+1) 1
  | n+1, s, p => nextRow p s (row n s p)

theorem row_correct (n s : Nat) (p : ℚ) (i : Fin (s+1)) :
    (row n s p)[i.val] = recurrence n i.val p := by
  induction n generalizing i with
  | zero => simp only [row, Vector.getElem_replicate, recurrence]
  | succ n ih =>
      rw [row, nextRow, Vector.getElem_ofFn]
      change (if i.val = 0 then (1-p)*(row n s p)[0]
        else (1-p)*(row n s p)[i.val] + p*(row n s p)[i.val-1]'(by omega)) =
          recurrence (n+1) i.val p
      by_cases hi : i.val = 0
      · rw [ite_eq_left hi, ih ⟨0, by omega⟩]
        simp [hi, recurrence]
      · rw [ite_eq_right hi, ih i, ih ⟨i.val-1, by omega⟩]
        change (1-p)*recurrence n i.val p + p*recurrence n (i.val-1) p = recurrence (n+1) i.val p
        obtain ⟨j, he⟩ := Nat.exists_eq_succ_of_ne_zero hi
        simp [he, recurrence]

/-- Exact rational evaluation in O(n(s+1)) arithmetic operations and O(s+1)
space. No Float conversion or approximation enters a p-value comparison. -/
def evaluate (n s : Nat) (p : ℚ) : ℚ := (row n s p)[s]

theorem evaluate_correct (n s : Nat) (p : ℚ) : evaluate n s p = recurrence n s p :=
  row_correct n s p ⟨s, by omega⟩

end Stochastic.BinomialCDF
