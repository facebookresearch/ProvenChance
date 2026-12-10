-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Pairwise
public import Stochastic.Loop

@[expose] public section

namespace Stochastic.CounterFold

variable {p : Nat}

/-- Linear-time forward evaluation for any executable counter function. -/
def fold {α : Type*} (step : α → Fin p → α) (counter : Fin p → Fin p) :
    (n offset : Nat) → offset + n ≤ p → α → α
  | 0, _, _, initial => initial
  | n+1, offset, h, initial => fold step counter n (offset+1) (by omega)
      (step initial (counter ⟨offset, by omega⟩))

theorem fold_eq {α : Type*} (step : α → Fin p → α) (counter : Fin p → Fin p)
    (n offset : Nat) (h : offset+n ≤ p) (initial : α) :
    fold step counter n offset h initial = Program.foldValues step n initial
      (fun i => counter ⟨offset+i.val, by omega⟩) := by
  induction n generalizing offset initial with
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
    (counter : Fin p → Fin p) (n offset : Nat) (h : offset+n ≤ p) (initial : α) :
    f (fold source counter n offset h initial) = fold target counter n offset h (f initial) := by
  induction n generalizing offset initial with
  | zero => rfl
  | succ n ih => simp only [fold, ih, hstep]

def evaluate {α : Type*} (ops : MeanOps α) (n : Nat) (hnp : n ≤ p)
    (data : Fin p → α) (counter : Fin p → Fin p) : α :=
  ops.divideByNat (fold (fun total i => ops.add total (data i)) counter
    n 0 (by simpa only [Nat.zero_add] using hnp) ops.zero) n

theorem evaluate_eq {α : Type*} (ops : MeanOps α) (n : Nat) (hnp : n ≤ p)
    (data : Fin p → α) (counter : Fin p → Fin p) :
    evaluate ops n hnp data counter = ops.divideByNat
      (Program.foldValues (fun total i => ops.add total (data i)) n ops.zero
        (fun i => counter (Fin.castLE hnp i))) n := by
  unfold evaluate
  rw [fold_eq]
  simp only [Nat.zero_add]
  rfl

theorem evaluate_real (n : Nat) (hnp : n ≤ p) (data : Fin p → ℝ)
    (counter : Fin p → Fin p) :
    evaluate MeanOps.real n hnp data counter =
      (∑ i : Fin n, data (counter (Fin.castLE hnp i))) / (n : ℝ) := by
  simp only [evaluate_eq, MeanOps.real, foldValues_sum, zero_add]

/-- Inspect each completed prefix before consuming the next counter.
Exhaustion and a satisfied stopping rule remain distinct. -/
def scan {α : Type*} (step : α → Fin p → α) (done : α → Bool) (counter : Fin p → Fin p) :
    (n offset : Nat) → offset+n ≤ p → α → Stopped α
  | n, offset, h, initial =>
    if done initial then ⟨initial, 0, true⟩
    else match n with
    | 0 => ⟨initial, 0, false⟩
    | n+1 => (scan step done counter n (offset+1) (by omega)
        (step initial (counter ⟨offset, by omega⟩))).advance

theorem scan_eq {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (counter : Fin p → Fin p) (n offset : Nat) (h : offset+n ≤ p) (initial : α) :
    scan step done counter n offset h initial = Program.scanUntil n step done initial
      (fun i => counter ⟨offset+i.val, by omega⟩) := by
  induction n generalizing offset initial with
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

theorem scan_steps {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (counter : Fin p → Fin p) (n offset : Nat) (h : offset+n ≤ p) (initial : α) :
    (scan step done counter n offset h initial).steps ≤ n := by
  rw [scan_eq]
  exact Program.scanUntil_steps _ _ _ _ _

theorem scan_halted {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (counter : Fin p → Fin p) (n offset : Nat) (h : offset+n ≤ p) (initial : α)
    (halted : (scan step done counter n offset h initial).halted = true) :
    done (scan step done counter n offset h initial).value = true := by
  rw [scan_eq] at halted ⊢
  exact Program.scanUntil_halted _ _ _ _ _ halted

theorem scan_timeout {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (counter : Fin p → Fin p) (n offset : Nat) (h : offset+n ≤ p) (initial : α)
    (halted : (scan step done counter n offset h initial).halted = false) :
    done (fold step counter n offset h initial) = false := by
  rw [scan_eq] at halted
  rw [fold_eq]
  exact Program.scanUntil_timeout _ _ _ _ _ halted

/-- The returned state is the forward fold at the returned prefix length.
This connects an arbitrary stopping predicate to a simultaneous event. -/
theorem scan_prefix {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (counter : Fin p → Fin p) (n offset : Nat) (h : offset+n ≤ p) (initial : α) :
    (scan step done counter n offset h initial).value =
      fold step counter (scan step done counter n offset h initial).steps offset
        (by have hs := scan_steps step done counter n offset h initial; omega) initial := by
  induction n generalizing offset initial with
  | zero =>
    cases hd : done initial <;> simp only [scan, hd, Bool.false_eq_true, ↓reduceIte, fold]
  | succ n ih =>
    by_cases hd : done initial = true
    · simp only [scan, hd, ↓reduceIte, fold]
    · simp only [scan, hd, Bool.false_eq_true, ↓reduceIte, Stopped.advance, fold]
      exact ih (offset+1) _ _

end Stochastic.CounterFold
