-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.CounterFold

@[expose] public section

/-! A finite checked trace certifies the actual forward counter scan,
including its first stopping time. All intermediate states, transitions,
pre-terminal decisions and the terminal decision are checked. The theorem
is generic in the state and counter; it does not assume a randomness law. -/

namespace Stochastic.CounterTrace

set_option maxHeartbeats 2000000

theorem scan_from {p : Nat} {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (keys : Fin p → Fin p) (n H : Nat) (hN : n ≤ H) (hH : H ≤ p)
    (states : Fin (n+1) → α) (terminal : Bool)
    (hstep : ∀ i : Fin n, step (states i.castSucc) (keys (Fin.castLE (hN.trans hH) i)) = states i.succ)
    (hbefore : ∀ i : Fin n, done (states i.castSucc) = false)
    (hfinal : done (states (Fin.last n)) = terminal)
    (hend : n < H → terminal = true)
    (fuel offset remaining : Nat) (hsum : offset+fuel = n) (hspan : offset+remaining = H) :
    CounterFold.scan step done keys remaining offset (by omega) (states ⟨offset,by omega⟩) =
      ⟨states (Fin.last n),fuel,terminal⟩ := by
  induction fuel generalizing offset remaining with
  | zero =>
    have ho : offset = n := by omega
    subst offset
    change CounterFold.scan step done keys remaining n _ (states (Fin.last n)) = _
    by_cases ht : terminal = true
    · cases remaining <;> simp only [CounterFold.scan,hfinal,ht,↓reduceIte]
    · have hf : terminal = false := by cases terminal <;> simp_all
      have heq : H = n := by
        by_contra hne
        exact ht (hend (by omega))
      have hr : remaining = 0 := by omega
      subst remaining
      simp only [CounterFold.scan,hfinal,hf,Bool.false_eq_true,↓reduceIte]
  | succ fuel ih =>
    have ho : offset < n := by omega
    let i : Fin n := ⟨offset,ho⟩
    have hb : done (states ⟨offset,by omega⟩) = false := hbefore i
    have hs : step (states ⟨offset,by omega⟩) (keys ⟨offset,by omega⟩) =
        states ⟨offset+1,by omega⟩ := hstep i
    cases remaining with
    | zero => omega
    | succ remaining =>
      rw [CounterFold.scan,hb]
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [hs,ih (offset+1) remaining (by omega) (by omega)]
      rfl

def Checked {p : Nat} {α : Type*} (step : α → Fin p → α) (done : α → Bool)
    (keys : Fin p → Fin p) (n H : Nat) (hN : n ≤ H) (hH : H ≤ p)
    (initial : α) (states : Fin (n+1) → α) (terminal : Bool) : Prop :=
  states 0 = initial ∧
    (∀ i : Fin n, step (states i.castSucc) (keys (Fin.castLE (hN.trans hH) i)) = states i.succ) ∧
    (∀ i : Fin n, done (states i.castSucc) = false) ∧
    done (states (Fin.last n)) = terminal ∧ (n < H → terminal = true)

instance checkedDecidable {p : Nat} {α : Type*} [DecidableEq α] (step : α → Fin p → α) (done : α → Bool)
    (keys : Fin p → Fin p) (n H : Nat) (hN : n ≤ H) (hH : H ≤ p)
    (initial : α) (states : Fin (n+1) → α) (terminal : Bool) :
    Decidable (Checked step done keys n H hN hH initial states terminal) := by
  unfold Checked
  infer_instance

def check {p : Nat} {α : Type*} [DecidableEq α] (step : α → Fin p → α) (done : α → Bool)
    (keys : Fin p → Fin p) (n H : Nat) (hN : n ≤ H) (hH : H ≤ p)
    (initial : α) (states : Fin (n+1) → α) (terminal : Bool) : Bool :=
  decide (Checked step done keys n H hN hH initial states terminal)

theorem checked_sound {p : Nat} {α : Type*} [DecidableEq α]
    (step : α → Fin p → α) (done : α → Bool) (keys : Fin p → Fin p)
    (n H : Nat) (hN : n ≤ H) (hH : H ≤ p) (initial : α) (states : Fin (n+1) → α) (terminal : Bool)
    (hcheck : check step done keys n H hN hH initial states terminal = true) :
    CounterFold.scan step done keys H 0 (by omega) initial = ⟨states (Fin.last n),n,terminal⟩ := by
  have h : Checked step done keys n H hN hH initial states terminal := of_decide_eq_true hcheck
  rcases h with ⟨hzero,hstep,hbefore,hfinal,hend⟩
  rw [← hzero]
  exact scan_from step done keys n H hN hH states terminal hstep hbefore hfinal hend n 0 H (by omega) (by omega)

end Stochastic.CounterTrace
