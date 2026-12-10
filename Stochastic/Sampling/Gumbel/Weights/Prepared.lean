-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Source
@[expose] public section
namespace Stochastic.GumbelWeights
open GumbelMidpoint

/-- Native weights are decoded exactly and checked before logarithms or
entropy. The admitted interval contains ordinary normalized vocabularies
and permits exact rational totals that need not fit a Float. -/
structure Profile (n : Nat) where
  weights : Vector Float (n+1)
  finite : ∀ i : Fin (n+1),weights[i.val].isFinite=true
  lower : ∀ i : Fin (n+1),(1 : ℚ)/2^33≤Numeric.IEEE.observed weights[i.val]
  upper : ∀ i : Fin (n+1),Numeric.IEEE.observed weights[i.val]≤2^33
  entries_limit : n+1≤150000

def prepare {n : Nat} (weights : Vector Float (n+1)) : Except String (Profile n) :=
  if count : n+1≤150000 then
    if checked : ∀ i : Fin (n+1),weights[i.val].isFinite=true ∧
        (1 : ℚ)/2^33≤Numeric.IEEE.observed weights[i.val] ∧
        Numeric.IEEE.observed weights[i.val]≤2^33 then
      .ok {
        weights := weights
        finite := fun i => (checked i).1
        lower := fun i => (checked i).2.1
        upper := fun i => (checked i).2.2
        entries_limit := count}
    else .error "Gumbel weights must be finite and lie between 2^-33 and 2^33"
  else .error "Gumbel vocabulary exceeds 150000 entries"

theorem Profile.real_lower {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    (1 : ℝ)/2^33≤Numeric.IEEE.real profile.weights[i.val] := by
  have h : ((1/2^33 : ℚ) : ℝ)≤(Numeric.IEEE.observed profile.weights[i.val] : ℝ) :=
    Rat.cast_le.mpr (profile.lower i)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,Numeric.IEEE.observed_cast] using h

theorem Profile.real_upper {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    Numeric.IEEE.real profile.weights[i.val]≤(2 : ℝ)^33 := by
  have h : (Numeric.IEEE.observed profile.weights[i.val] : ℝ)≤((2^33 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (profile.upper i)
  simpa only [Rat.cast_pow,Rat.cast_ofNat,Numeric.IEEE.observed_cast] using h

theorem Profile.positive {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    0<Numeric.IEEE.real profile.weights[i.val] := lt_of_lt_of_le (by positivity) (profile.real_lower i)

theorem Profile.log_bound {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    |Real.log (Numeric.IEEE.real profile.weights[i.val])|≤33 := by
  have lower := Real.log_le_log (by positivity : (0 : ℝ)<1/2^33) (profile.real_lower i)
  have upper := Real.log_le_log (profile.positive i) (profile.real_upper i)
  rw [one_div,Real.log_inv,Real.log_pow] at lower
  rw [Real.log_pow] at upper
  have two : Real.log 2≤1 := by
    simpa only [show (2 : ℝ)-1=1 from by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  norm_num only [Nat.cast_ofNat] at lower upper
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def Profile.logits {n : Nat} (profile : Profile n) : Fin (n+1) → Float :=
  fun i => CorrectLogFloat.log profile.weights[i.val]

theorem Profile.logits_finite {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    (profile.logits i).isFinite=true :=
  CorrectLogFloat.log_finite _ (profile.finite i) (profile.positive i)
    ((profile.log_bound i).trans_lt ((by norm_num : (33 : ℝ)<100).trans GumbelNumeric.log_range))

theorem Profile.log_error {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    |Numeric.IEEE.real (profile.logits i)-Real.log (Numeric.IEEE.real profile.weights[i.val])|≤(34 : ℝ)/2^53 := by
  have h := CorrectLogFloat.log_error _ (profile.finite i) (profile.positive i)
    ((profile.log_bound i).trans_lt ((by norm_num : (33 : ℝ)<100).trans GumbelNumeric.log_range))
  rw [GumbelNumeric.unit_roundoff] at h
  have bound := profile.log_bound i
  have underflow := GumbelNumeric.underflow_small
  change |Numeric.IEEE.real (profile.logits i)-Real.log (Numeric.IEEE.real profile.weights[i.val])|≤_ at h
  norm_num at h bound underflow ⊢
  linarith

theorem Profile.logits_bound {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    |Numeric.IEEE.real (profile.logits i)|≤34 := by
  have triangle := abs_sub_le (Numeric.IEEE.real (profile.logits i))
    (Real.log (Numeric.IEEE.real profile.weights[i.val])) 0
  simp only [sub_zero] at triangle
  have h := profile.log_error i
  have bound := profile.log_bound i
  norm_num at h bound triangle ⊢
  linarith

end Stochastic.GumbelWeights
