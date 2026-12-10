-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Weights.Prepared
@[expose] public section
namespace Stochastic.GumbelMidpoint

/-- A validated score vector is shared by temperature-scaled logits and
correctly rounded logarithms of stored weights. -/
structure PreparedScores (n : Nat) where
  values : Fin (n+1) → Float
  finite : ∀ i,(values i).isFinite=true
  bounded : ∀ i,|Numeric.IEEE.observed (values i)|≤1024
  entries_limit : n+1≤150000

def Profile.preparedScores {n : Nat} (profile : Profile n) : PreparedScores n :=
  ⟨profile.scaled,profile.scaled_finite,profile.scaled_bound,profile.entries_limit⟩

theorem PreparedScores.real_bound {n : Nat} (profile : PreparedScores n) (i : Fin (n+1)) :
    |Numeric.IEEE.real (profile.values i)|≤1024 := by
  have h : |(Numeric.IEEE.observed (profile.values i) : ℝ)|≤(1024 : ℝ) := by
    exact_mod_cast profile.bounded i
  rwa [Numeric.IEEE.observed_cast] at h

end Stochastic.GumbelMidpoint
namespace Stochastic.GumbelWeights

def Profile.preparedScores {n : Nat} (profile : Profile n) : GumbelMidpoint.PreparedScores n :=
  { values := profile.logits
    finite := profile.logits_finite
    bounded := fun i => by
      have bounded : |Numeric.IEEE.real (profile.logits i)|≤(1024 : ℝ) :=
        (profile.logits_bound i).trans (by norm_num)
      rw [← Numeric.IEEE.observed_cast] at bounded
      exact_mod_cast bounded
    entries_limit := profile.entries_limit }

end Stochastic.GumbelWeights
