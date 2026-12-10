-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Score
@[expose] public section
namespace Stochastic.GumbelMidpoint

/-- The constructor checks stored logits and native temperature division
before entropy is requested. Its range is wide enough for ordinary logits,
and its size limit covers vocabularies of 150,000 entries. -/
structure Profile (n : Nat) where
  original : Fin (n+1) → Float
  temperature : Float
  scaled : Fin (n+1) → Float
  original_finite : ∀ i,(original i).isFinite=true
  temperature_finite : temperature.isFinite=true
  temperature_positive : 0<Numeric.IEEE.observed temperature
  scaling : ∀ i,scaled i=original i/temperature
  scaled_finite : ∀ i,(scaled i).isFinite=true
  scaled_bound : ∀ i,|Numeric.IEEE.observed (scaled i)|≤1024
  entries_limit : n+1≤150000

def prepare {n : Nat} (logits : Fin (n+1) → Float) (temperature : Float) : Except String (Profile n) :=
  if count : n+1≤150000 then
    if finite : temperature.isFinite=true then
      if positive : 0<Numeric.IEEE.observed temperature then
        let scaled := fun i => logits i/temperature
        if checked : ∀ i,(logits i).isFinite=true ∧ (scaled i).isFinite=true ∧
            |Numeric.IEEE.observed (scaled i)|≤1024 then
          .ok {
            original := logits
            temperature := temperature
            scaled := scaled
            original_finite := fun i => (checked i).1
            temperature_finite := finite
            temperature_positive := positive
            scaling := fun _ => rfl
            scaled_finite := fun i => (checked i).2.1
            scaled_bound := fun i => (checked i).2.2
            entries_limit := count}
        else .error "Gumbel logits must be finite and their stored temperature-scaled values must have magnitude at most 1024"
      else .error "Gumbel temperature must be positive"
    else .error "Gumbel temperature must be finite"
  else .error "Gumbel vocabulary exceeds 150000 entries"

theorem Profile.real_bound {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    |Numeric.IEEE.real (profile.scaled i)|≤1024 := by
  have cast : |(Numeric.IEEE.observed (profile.scaled i) : ℝ)|≤(1024 : ℝ) := by
    exact_mod_cast profile.scaled_bound i
  rwa [Numeric.IEEE.observed_cast] at cast

theorem Profile.temperature_real_positive {n : Nat} (profile : Profile n) :
    0<Numeric.IEEE.real profile.temperature := by
  have cast : (0 : ℝ)<(Numeric.IEEE.observed profile.temperature : ℝ) := by
    exact_mod_cast profile.temperature_positive
  rwa [Numeric.IEEE.observed_cast] at cast

theorem Profile.byte_budget {n : Nat} (profile : Profile n) : (n+1)*8≤1200000 := by
  have limit := profile.entries_limit
  omega

end Stochastic.GumbelMidpoint
