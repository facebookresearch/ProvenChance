-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BitExecution
public import Stochastic.Sampling.FairBitSuffix

@[expose] public section
namespace Stochastic.BitProgram
open MeasureTheory
variable {α : Type} {n : Nat}

/-- Only the prefix actually queried can affect either the value or the cost. -/
theorem run_agrees_on_queries (p : BitProgram α n) (bits other : Fin n → Bool)
    (h : ∀ i : Fin n, i.val < (run p bits).2 → bits i = other i) :
    run p other = run p bits := by
  induction p with
  | pure => rfl
  | @draw n next ih =>
    have hzero : bits 0 = other 0 := h 0 (by simp only [run,increment,Fin.val_zero]; omega)
    have ht : ∀ i : Fin n, i.val < (run (next (bits 0)) (Fin.tail bits)).2 →
        Fin.tail bits i = Fin.tail other i := by
      intro i hi
      exact h i.succ (by simp only [run,increment,Fin.val_succ]; omega)
    simp only [run]
    rw [← hzero,ih (bits 0) (Fin.tail bits) (Fin.tail other) ht]

def fillPrefix (n : Nat) (chunk : Fin n → Bool) (i : Nat) : Bool :=
  if h : i<n then chunk ⟨i,h⟩ else false

theorem fillPrefix_agrees (n : Nat) (bits : Nat → Bool) (i : Nat) (hi : i<n) :
    fillPrefix n (FairBitStream.take n bits) i = bits i := by
  simp only [fillPrefix,dite_eq_left hi,FairBitStream.take]

/-- The event of returning a value at exactly k queries is a k-bit cylinder,
even when the written program has a larger budget. -/
theorem result_cost_cylinder (p : BitProgram α n) (value : α) (k : Nat) :
    {bits : Nat → Bool | run p (FairBitStream.take n bits) = (value,k)} =
      FairBitStream.take k ⁻¹' {chunk | run p (FairBitStream.take n (fillPrefix k chunk)) = (value,k)} := by
  ext bits
  constructor
  · intro h
    have ha : run p (FairBitStream.take n (fillPrefix k (FairBitStream.take k bits))) =
        run p (FairBitStream.take n bits) := by
      apply run_agrees_on_queries
      intro i hi
      rw [h] at hi
      exact (fillPrefix_agrees k bits i.val hi).symm
    exact ha.trans h
  · intro h
    have ha : run p (FairBitStream.take n bits) =
        run p (FairBitStream.take n (fillPrefix k (FairBitStream.take k bits))) := by
      apply run_agrees_on_queries
      intro i hi
      change i.val < (run p (FairBitStream.take n (fillPrefix k (FairBitStream.take k bits)))).2 at hi
      rw [h] at hi
      exact fillPrefix_agrees k bits i.val hi
    exact ha.trans h

/-- A bounded run at its actual query count leaves the remaining infinite
fair-bit stream independent of its complete value-and-cost atom. -/
theorem result_cost_suffix_factor (p : BitProgram α n) (value : α) (k : Nat)
    (B : Set (Nat → Bool)) (hB : MeasurableSet B) :
    FairBitStream.measure ({bits | run p (FairBitStream.take n bits) = (value,k)} ∩
      (FairBitStream.suffix k ⁻¹' B)) =
      FairBitStream.measure {bits | run p (FairBitStream.take n bits) = (value,k)}*
        FairBitStream.measure B := by
  rw [result_cost_cylinder p value k]
  exact FairBitStream.cylinder_suffix_factor k _ B (Set.toFinite _).measurableSet hB

end Stochastic.BitProgram
