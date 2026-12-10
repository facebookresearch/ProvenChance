-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalWeights
public import Stochastic.Sampling.UntilCorrectness

@[expose] public section
namespace Stochastic.CategoricalDigits

structure Table.Cursor {M : Nat} (table : Table M) where
  depth : Nat
  cache : table.Cache depth
  state : Fin (table.active depth)

def Table.Cursor.initial {M : Nat} (table : Table M) : table.Cursor :=
  ⟨0,Table.Cache.initial table,⟨0,by rw [table.active_initial]; decide⟩⟩

def Table.Cursor.advance {M : Nat} {table : Table M} (cursor : table.Cursor) (bit : Bool) :
    (Fin M × Nat) ⊕ table.Cursor :=
  match cursor.cache.childrenEquiv (cursor.state,bit) with
  | .inl leaf => .inl (cursor.cache.leaf leaf,cursor.depth+1)
  | .inr next => .inr ⟨cursor.depth+1,cursor.cache.next,next⟩

def Table.Cursor.step {M : Nat} {table : Table M} {m : Type → Type} [Monad m]
    (coin : m Bool) (cursor : table.Cursor) : m ((Fin M × Nat) ⊕ table.Cursor) := do
  return cursor.advance (← coin)

/-- Cumulative accepted query count, with exhaustion preserved as `none`. -/
def acceptedWithCost {M : Nat} (depth : Nat) (result : Option (Fin M) × Nat) : Option (Fin M × Nat) :=
  result.1.map (fun value => (value,depth+result.2))

theorem Table.Cursor.budget_interpret {M : Nat} {table : Table M} {m : Type → Type}
    [Monad m] [LawfulMonad m] (coin : m Bool) (fuel : Nat) (cursor : table.Cursor) :
    Until.runBudget (Table.Cursor.step coin) fuel cursor =
      (BitProgram.interpret coin (cursor.cache.grow fuel cursor.state)) >>=
        (fun result => pure (acceptedWithCost cursor.depth result)) := by
  induction fuel generalizing cursor with
  | zero => simp [Until.runBudget,Table.Cache.grow,BitProgram.interpret,acceptedWithCost]
  | succ fuel ih =>
    simp only [Until.runBudget,Table.Cursor.step,Table.Cache.grow,BitProgram.interpret,bind_assoc,pure_bind]
    congr 1
    funext bit
    unfold Table.Cursor.advance
    cases hs : cursor.cache.childrenEquiv (cursor.state,bit) with
    | inl leaf => simp [acceptedWithCost,BitProgram.interpret,BitProgram.increment]
    | inr next =>
      change Until.runBudget (Table.Cursor.step coin) fuel
        ⟨cursor.depth+1,cursor.cache.next,next⟩ =
        (BitProgram.interpret coin (cursor.cache.next.grow fuel next)) >>=
          (fun result => pure (acceptedWithCost cursor.depth (BitProgram.increment result)))
      rw [ih]
      congr 1
      funext result
      cases result with
      | mk value count =>
        cases value <;> simp [acceptedWithCost,BitProgram.increment,Nat.add_comm,Nat.add_left_comm]

/-- The unbounded driver reads one buffered bit for each actual DDG transition. -/
def Table.runUnbounded {M : Nat} (table : Table M) {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (coin : m Bool) : m (Fin M × Nat) :=
  haveI : Nonempty (Fin M × Nat) := ⟨(⟨0,table.size_positive⟩,0)⟩
  Until.run (Table.Cursor.step coin) (Table.Cursor.initial table)

def Table.executeFromSource {M : Nat} (table : Table M) (readBytes : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO ((Fin M × Nat) × BitProgram.Buffer) :=
  (table.runUnbounded (BitProgram.systemBit readBytes)) buffer

def Table.execute {M : Nat} (table : Table M) (buffer : BitProgram.Buffer := {}) :
    IO ((Fin M × Nat) × BitProgram.Buffer) := table.executeFromSource IO.getRandomBytes buffer


def Weights.cachedSampler {M : Nat} (data : Weights M) (fuel : Nat) : BitProgram (Option (Fin M)) fuel :=
  if h : ∀ i, data.weights i < data.denominator then (data.table h).cachedSampler fuel
  else .pure (some (data.pureIndex h))

theorem Weights.cachedSampler_correct {M : Nat} (data : Weights M) (fuel : Nat) :
    data.cachedSampler fuel = data.sampler fuel := by
  unfold Weights.cachedSampler Weights.sampler
  split_ifs with h
  · exact (data.table h).cachedSampler_correct fuel
  · rfl

theorem Weights.cachedSampler_pure_of_weight {M : Nat} (data : Weights M)
    (i : Fin M) (hi : data.weights i=data.denominator) (fuel : Nat) :
    data.cachedSampler fuel = .pure (some i) := by
  have hnot : ¬∀ j, data.weights j < data.denominator := by
    intro h
    have hbad := h i
    rw [hi] at hbad
    exact Nat.lt_irrefl _ hbad
  simp only [Weights.cachedSampler,dite_eq_right hnot]
  have hp : data.pureIndex hnot=i := by
    by_contra hne
    have hz := data.other_zero i hi (data.pureIndex hnot) hne
    rw [data.pureIndex_weight hnot] at hz
    exact (Nat.ne_of_gt data.positive) hz
  rw [hp]


def Weights.runUnbounded {M : Nat} (data : Weights M) {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (coin : m Bool) : m (Fin M × Nat) :=
  if h : ∀ i, data.weights i < data.denominator then (data.table h).runUnbounded coin
  else pure (data.pureIndex h,0)

def Weights.executeFromSource {M : Nat} (data : Weights M) (readBytes : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO ((Fin M × Nat) × BitProgram.Buffer) :=
  (data.runUnbounded (BitProgram.systemBit readBytes)) buffer

def Weights.execute {M : Nat} (data : Weights M) (buffer : BitProgram.Buffer := {}) :
    IO ((Fin M × Nat) × BitProgram.Buffer) := data.executeFromSource IO.getRandomBytes buffer

theorem Weights.pure_execute {M : Nat} (data : Weights M)
    (h : ¬∀ i, data.weights i < data.denominator) (readBytes : USize → IO ByteArray)
    (buffer : BitProgram.Buffer) :
    data.executeFromSource readBytes buffer = pure ((data.pureIndex h,0),buffer) := by
  simp only [Weights.executeFromSource,Weights.runUnbounded,dite_eq_right h]
  rfl

end Stochastic.CategoricalDigits
