-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BitSequence
public import Stochastic.Statistics.RademacherMoments

@[expose] public section

/-! One bounded fair-bit program, interpreted as an executable query
procedure and a probability law. Pure branches stop reading immediately;
the budget bounds queries without requiring every branch to use it all.
The law theorem includes the value and the actual query count. -/

namespace Stochastic

universe u v

inductive BitProgram (α : Type u) : Nat → Type u where
  | pure {n : Nat} (value : α) : BitProgram α n
  | draw {n : Nat} (next : Bool → BitProgram α n) : BitProgram α (n+1)

namespace BitProgram

variable {α : Type u} {β : Type v} {n : Nat}

def map (f : α → β) : {n : Nat} → BitProgram α n → BitProgram β n
  | _,.pure value => .pure (f value)
  | _+1,.draw next => .draw fun bit => map f (next bit)

def increment (value : α × Nat) : α × Nat := (value.1,value.2+1)

def run : {n : Nat} → BitProgram α n → (Fin n → Bool) → α × Nat
  | _,.pure value,_ => (value,0)
  | _+1,.draw next,bits => increment (run (next (bits 0)) (Fin.tail bits))

def evaluation : {n : Nat} → BitProgram α n → Program (α × Nat)
  | _,.pure value => .pure (value,0)
  | _+1,.draw next => Program.coin.bind fun bit => (evaluation (next bit)).map increment

def program (p : BitProgram α n) : Program α := (evaluation p).map Prod.fst

theorem run_map (f : α → β) (p : BitProgram α n) (bits : Fin n → Bool) :
    run (map f p) bits = (f (run p bits).1,(run p bits).2) := by
  induction p with
  | pure => rfl
  | draw next ih =>
    simp only [map,run,ih,increment]

def pad : {n m : Nat} → n ≤ m → BitProgram α n → BitProgram α m
  | _,_,_,.pure value => .pure value
  | _+1,0,h,.draw _ => False.elim (Nat.not_succ_le_zero _ h)
  | _+1,_+1,h,.draw next => .draw fun bit => pad (Nat.le_of_succ_le_succ h) (next bit)

theorem run_pad {m : Nat} (h : n ≤ m) (p : BitProgram α n) (bits : Fin m → Bool) :
    run (pad h p) bits = run p (fun i => bits (Fin.castLE h i)) := by
  induction p generalizing m with
  | @pure n value => cases n <;> cases m <;> simp only [pad,run]
  | @draw n next ih =>
    cases m with
    | zero => omega
    | succ m =>
      change increment (run (pad (Nat.le_of_succ_le_succ h) (next (bits 0))) (Fin.tail bits)) =
        increment (run (next (bits 0))
          (fun i => Fin.tail bits (Fin.castLE (Nat.le_of_succ_le_succ h) i)))
      exact congrArg increment (ih (bits 0) _ (Fin.tail bits))

def read : (n : Nat) → BitProgram (Fin n → Bool) n
  | 0 => .pure Fin.elim0
  | n+1 => .draw fun bit => (read n).map (Fin.cons bit)

theorem run_read (n : Nat) (bits : Fin n → Bool) : run (read n) bits = (bits,n) := by
  induction n with
  | zero =>
    apply Prod.ext
    · exact funext fun i => Fin.elim0 i
    · rfl
  | succ n ih =>
    simp only [read,run,run_map,ih,increment]
    exact congrArg (fun values => (values,n+1)) (Fin.cons_self_tail bits)

theorem query_bound (p : BitProgram α n) (bits : Fin n → Bool) : (run p bits).2 ≤ n := by
  induction p with
  | pure => exact Nat.zero_le _
  | draw next ih =>
    simp only [run,increment]
    exact Nat.succ_le_succ (ih (bits 0) (Fin.tail bits))

theorem run_cons (next : Bool → BitProgram α n) (bit : Bool) (bits : Fin n → Bool) :
    run (.draw next) (Fin.cons bit bits) = increment (run (next bit) bits) := by
  simp only [run,Fin.cons_zero,Fin.tail_cons]

/-- A complete value-and-cost law, derived from the written query program.
Unused suffix bits are marginalized rather than queried by the interpreter. -/
theorem law (p : BitProgram α n) :
    (Program.iid n Program.coin).law.map (run p) = (evaluation p).law := by
  induction p with
  | pure value =>
    simp only [run,evaluation,Program.law_pure]
    exact PMF.map_const _ _
  | @draw n next ih =>
    rw [Program.iid,Program.law_bind,PMF.map_bind]
    simp only [evaluation,Program.law_bind,Program.law_map]
    apply congrArg (PMF.bind Program.coin.law)
    funext bit
    simp only [PMF.map_comp]
    have he : run (.draw next) ∘ Fin.cons bit = increment ∘ run (next bit) := by
      funext bits
      exact run_cons next bit bits
    rw [he,← PMF.map_comp,ih]

theorem value_law (p : BitProgram α n) :
    (Program.iid n Program.coin).law.map (fun bits => (run p bits).1) = (program p).law := by
  have h := congrArg (fun law : PMF (α × Nat) => law.map Prod.fst) (law p)
  simpa only [PMF.map_comp,Function.comp_def,program,Program.law_map] using h

def fromWords {w : Nat} (p : BitProgram α n) (hn : n ≤ w*64)
    (words : EntropyVector.Words w) : α × Nat := run p (EntropyBits.takeBits n hn words)

theorem word_law {w : Nat} (p : BitProgram α n) (hn : n ≤ w*64) :
    (EntropyVector.seedProgram w).law.map (fromWords p hn) = (evaluation p).law := by
  have h := congrArg (fun law : PMF (Fin n → Bool) => law.map (run p))
    (EntropyBits.takeBits_law n hn)
  simp only [PMF.map_comp,Function.comp_def,EntropyBits.bitProgram] at h
  exact h.trans (law p)

end BitProgram

end Stochastic
