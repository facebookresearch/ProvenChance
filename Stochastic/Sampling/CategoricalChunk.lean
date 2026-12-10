-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Verification.CategoricalBatch
@[expose] public section

/-! Compose checked batch chunks without re-evaluating previous output histories. -/

namespace Stochastic.CategoricalDigits
def Samples.append {M : Nat} (left right : Samples M) : Samples M :=
  {outputs := left.outputs ++ right.outputs
   queries := left.queries+right.queries
   accepted := left.accepted+right.accepted
   exhausted := left.exhausted+right.exhausted}

theorem Samples.append_empty {M : Nat} (left : Samples M) : left.append {}=left := by
  cases left
  simp only [Samples.append,Array.append_empty,Nat.add_zero]

theorem Samples.append_push {M : Nat} (left right : Samples M) (result : Option (Fin M) × Nat) :
    (left.append right).push result=left.append (right.push result) := by
  cases left
  cases right
  cases result
  simp only [Samples.append,Samples.push,Array.push_append,Nat.add_assoc]

theorem Samples.fold_append {M : Nat} (outputs : Nat → Option (Fin M) × Nat)
    (count start : Nat) (left right : Samples M) :
    Samples.fold outputs count start (left.append right)=left.append (Samples.fold outputs count start right) := by
  induction count generalizing start right with
  | zero => rfl
  | succ count ih =>
      simp only [Samples.fold,Samples.append_push,ih]

theorem Samples.fold_from_empty {M : Nat} (outputs : Nat → Option (Fin M) × Nat)
    (count start : Nat) (samples : Samples M) :
    Samples.fold outputs count start samples=samples.append (Samples.fold outputs count start {}) := by
  have h := Samples.fold_append outputs count start samples {}
  rw [Samples.append_empty] at h
  exact h

end Stochastic.CategoricalDigits
