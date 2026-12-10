-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Argmax.Basic
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section
namespace Stochastic.OrderedArgmax

theorem choose_rat_cast {n : Nat} (scores : Fin (n+1) → ℚ) :
    choose (fun i => (scores i : ℝ))=choose scores := by
  apply (choose_eq_iff _ _).mpr
  have best := choose_wins n scores
  intro j
  refine ⟨?_,?_⟩
  · change (scores j : ℝ)≤(scores (choose scores) : ℝ)
    exact_mod_cast (best j).1
  · intro equal
    change (scores j : ℝ)=(scores (choose scores) : ℝ) at equal
    have same : scores j=scores (choose scores) := by exact_mod_cast equal
    exact (best j).2 same

end Stochastic.OrderedArgmax
