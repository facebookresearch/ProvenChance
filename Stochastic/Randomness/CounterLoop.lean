-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Pairwise
public import Stochastic.Loop

@[expose] public section

namespace Stochastic.CounterLoop

variable {p : Nat} [Fact p.Prime]

/-- A forward counter fold. The executable does not retain nested `Fin.tail`
closures as the horizon grows. -/
def fold {α : Type*} (step : α → Fin p → α) (pair : Fin p × Fin p) :
    (n k : Nat) → k + n ≤ p → α → α
  | 0, _k, _hk, initial => initial
  | n + 1, k, hk, initial => fold step pair n (k + 1) (by omega)
      (step initial (PairwiseGenerator.index pair ⟨k, by omega⟩))

theorem fold_eq {α : Type*} (step : α → Fin p → α) (pair : Fin p × Fin p)
    (n k : Nat) (hk : k + n ≤ p) (initial : α) :
    fold step pair n k hk initial = Program.foldValues step n initial
      (fun i => PairwiseGenerator.index pair ⟨k + i.val, by omega⟩) := by
  induction n generalizing k initial with
  | zero => rfl
  | succ n ih =>
      simp only [fold, Program.foldValues]
      rw [ih]
      congr 1
      funext i
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

theorem fold_hom {α β : Type*} (source : α → Fin p → α) (target : β → Fin p → β)
    (f : α → β) (hstep : ∀ state i, f (source state i) = target (f state) i)
    (pair : Fin p × Fin p) (n k : Nat) (hk : k + n ≤ p) (initial : α) :
    f (fold source pair n k hk initial) = fold target pair n k hk (f initial) := by
  induction n generalizing k initial with
  | zero => rfl
  | succ n ih => simp only [fold, ih, hstep]

/-- Check the stopping predicate before the next counter is evaluated. The
result keeps success distinct from exhaustion of the finite horizon. -/
def scan {α : Type*} (step : α → Fin p → α) (done : α → Bool) (pair : Fin p × Fin p) :
    (n k : Nat) → k + n ≤ p → α → Stopped α
  | n, k, hk, initial =>
      if done initial then ⟨initial, 0, true⟩
      else match n with
      | 0 => ⟨initial, 0, false⟩
      | n + 1 => (scan step done pair n (k + 1) (by omega)
          (step initial (PairwiseGenerator.index pair ⟨k, by omega⟩))).advance

theorem scan_eq {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (pair : Fin p × Fin p) (n k : Nat) (hk : k + n ≤ p) (initial : α) :
    scan step done pair n k hk initial = Program.scanUntil n step done initial
      (fun i => PairwiseGenerator.index pair ⟨k + i.val, by omega⟩) := by
  induction n generalizing k initial with
  | zero => simp only [scan, Program.scanUntil]
  | succ n ih =>
      simp only [scan, Program.scanUntil]
      split
      · rfl
      · rw [ih]
        congr 2
        funext i
        congr 1
        apply Fin.ext
        simp only [Fin.val_succ]
        omega

theorem scan_hom {α β : Type*} (source : α → Fin p → α) (target : β → Fin p → β)
    (doneSource : α → Bool) (doneTarget : β → Bool) (f : α → β)
    (hstep : ∀ state i, f (source state i) = target (f state) i)
    (hdone : ∀ state, doneSource state = doneTarget (f state))
    (pair : Fin p × Fin p) (n k : Nat) (hk : k + n ≤ p) (initial : α) :
    Stopped.map f (scan source doneSource pair n k hk initial) =
      scan target doneTarget pair n k hk (f initial) := by
  induction n generalizing k initial with
  | zero =>
      simp only [scan, hdone]
      split <;> rfl
  | succ n ih =>
      simp only [scan, hdone]
      split
      · rfl
      · change (Stopped.map f (scan source doneSource pair n (k + 1) _
          (source initial _))).advance = _
        rw [ih, hstep]

theorem scan_steps {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (pair : Fin p × Fin p) (n k : Nat) (hk : k + n ≤ p) (initial : α) :
    (scan step done pair n k hk initial).steps ≤ n := by
  rw [scan_eq]
  exact Program.scanUntil_steps _ _ _ _ _

theorem scan_halted {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (pair : Fin p × Fin p) (n k : Nat) (hk : k + n ≤ p) (initial : α)
    (h : (scan step done pair n k hk initial).halted = true) :
    done (scan step done pair n k hk initial).value = true := by
  rw [scan_eq] at h ⊢
  exact Program.scanUntil_halted _ _ _ _ _ h

theorem scan_timeout {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (pair : Fin p × Fin p) (n k : Nat) (hk : k + n ≤ p) (initial : α)
    (h : (scan step done pair n k hk initial).halted = false) :
    done (fold step pair n k hk initial) = false := by
  rw [scan_eq] at h
  rw [fold_eq]
  exact Program.scanUntil_timeout _ _ _ _ _ h

end Stochastic.CounterLoop
