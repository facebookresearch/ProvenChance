-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Continuous.Law
@[expose] public section

namespace Stochastic.ContinuousSampling.Algorithm
universe u v
variable {α : Type u} {β : Type v}

theorem budget_mono {program : Algorithm α} {small large : Nat}
    (h : Budget program small) (hle : small ≤ large) : Budget program large := by
  induction h generalizing large with
  | pure value budget => exact Budget.pure value large
  | sample distribution next budget continuations ih =>
      cases large with
      | zero => omega
      | succ large =>
          exact Budget.sample distribution next large (fun value => ih value (by omega))
  | uniform count plan next budget continuations ih =>
      cases large with
      | zero => omega
      | succ large =>
          exact Budget.uniform count plan next large (fun value => ih value (by omega))

theorem budget_bind {program : Algorithm α} {next : α → Algorithm β} {first second : Nat}
    (hfirst : Budget program first) (hnext : ∀ value, Budget (next value) second) :
    Budget (program.bind next) (first+second) := by
  induction hfirst with
  | pure value budget =>
      exact budget_mono (hnext value) (by omega)
  | sample distribution continuation budget continuations ih =>
      simpa only [bind, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Budget.sample distribution (fun value => (continuation value).bind next)
          (budget+second) ih
  | uniform count plan continuation budget continuations ih =>
      simpa only [bind,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        Budget.uniform count plan (fun value => (continuation value).bind next) (budget+second) ih

theorem budget_map {program : Algorithm α} {budget : Nat}
    (h : Budget program budget) (f : α → β) : Budget (program.map f) budget := by
  simpa only [map, Nat.add_zero] using
    budget_bind h (fun value => Budget.pure (f value) 0)

theorem compile_map (program : Algorithm α) (f : α → β) :
    compile (program.map f) = (compile program).map f := by
  simp only [map, compile_bind, Program.map, compile]

/-- Chronological state-dependent iterations. Every step can choose its next
distribution from the preceding stored Float results. -/
def iterate (count : Nat) (step : α → Algorithm α) (initial : α) : Algorithm α :=
  match count with
  | 0 => .pure initial
  | count+1 => (step initial).bind (fun value => iterate count step value)

theorem budget_iterate (count : Nat) (step : α → Algorithm α) (perStep : Nat)
    (hstep : ∀ value, Budget (step value) perStep) (initial : α) :
    Budget (iterate count step initial) (count*perStep) := by
  induction count generalizing initial with
  | zero => simpa only [iterate, Nat.zero_mul] using Budget.pure initial 0
  | succ count ih =>
      simpa only [iterate, Nat.add_mul, Nat.one_mul, Nat.add_comm] using
        budget_bind (hstep initial) ih

/-- A vector of continuous draws in the same algorithm syntax. -/
def iid (count : Nat) (distribution : Distribution) : Algorithm (Fin count → Float) :=
  match count with
  | 0 => .pure Fin.elim0
  | count+1 => (draw distribution).bind
      (fun value => (iid count distribution).map (Fin.cons (α := fun _ => Float) value))

theorem budget_iid (count : Nat) (distribution : Distribution) :
    Budget (iid count distribution) count := by
  induction count with
  | zero => exact Budget.pure Fin.elim0 0
  | succ count ih =>
      exact Budget.sample distribution
        (fun value => (iid count distribution).map (Fin.cons (α := fun _ => Float) value))
        count (fun value => budget_map ih (Fin.cons (α := fun _ => Float) value))

theorem compile_iid (count : Nat) (distribution : Distribution) :
    compile (iid count distribution) = Program.iid count distribution.program := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [iid, compile_bind, compile_map, draw, compile, Program.bind_pure, ih, Program.iid]

end Stochastic.ContinuousSampling.Algorithm
