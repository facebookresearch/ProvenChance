-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.Walsh.LevelLaw
public import Stochastic.Analysis.Walsh.Schedule
public import Stochastic.Analysis.Concatenation
public import Stochastic.Analysis.LimitedProduct
@[expose] public section

namespace Stochastic.WalshTimeline
open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev LevelSeed (k : Nat) := WalshLevel.Seed k (WalshSchedule.multiplicity k)
abbrev LevelSite (k : Nat) := WalshLevel.Site k (WalshSchedule.multiplicity k)
abbrev Source := ∀ k, LevelSeed k

def offset (k : Nat) : Fin (WalshSchedule.multiplicity k) → WalshBlock.Bits k :=
  WalshLevel.offsets (WalshSchedule.multiplicity_le k)

theorem offset_injective (k : Nat) : Function.Injective (offset k) :=
  WalshLevel.offsets_injective _

def levelProgram (k : Nat) : Program (LevelSeed k) :=
  WalshLevel.seedProgram k (WalshSchedule.multiplicity k)

/-- Levels use independent finite fair-bit programs. This is an infinite
fresh-bit ensemble, not a deterministic expansion of a finite seed. -/
noncomputable def measure : Measure Source :=
  Measure.infinitePi (fun k => (levelProgram k).law.toMeasure)

instance : IsProbabilityMeasure measure := by
  unfold measure
  infer_instance

def siteEquiv (k : Nat) : LevelSite k ≃ Fin (WalshSchedule.length k) :=
  (Equiv.prodCongr (Equiv.refl _) (WalshLevel.bitEncoding k)).trans finProdFinEquiv

def timeline : Sigma LevelSite ≃ Nat :=
  (Equiv.sigmaCongrRight siteEquiv).trans
    (Concatenation.equiv WalshSchedule.length WalshSchedule.length_pos)

def value (site : Sigma LevelSite) (ω : Source) : ℤ :=
  WalshLevel.value (offset site.1) site.2 (ω site.1)

def timedValue (n : Nat) (ω : Source) : ℤ := value (timeline.symm n) ω

noncomputable def realValue (site : Sigma LevelSite) (ω : Source) : ℝ := value site ω

noncomputable def timedReal (n : Nat) (ω : Source) : ℝ := timedValue n ω

/-- Three-wise independence holds on all natural times simultaneously. -/
theorem limited_independent : LimitedIndependent 3 timedReal measure := by
  have all := LimitedProduct.limited_sigma (fun k => (levelProgram k).law.toMeasure)
    (fun k site => WalshLevel.realValue (offset k) site)
    (fun _ _ => Measurable.of_discrete) 3 (fun k => WalshLevel.limited_independent (offset k))
  intro t sites distinct budget
  exact all t (fun i => timeline.symm (sites i)) (timeline.symm.injective.comp distinct) budget

theorem unit (n : Nat) (ω : Source) : timedValue n ω * timedValue n ω = 1 :=
  WalshLevel.value_square _ _ _

def finiteValue (site : Sigma (fun k => Fin (WalshSchedule.length k))) (ω : Source) : ℤ :=
  WalshLevel.value (offset site.1) ((siteEquiv site.1).symm site.2) (ω site.1)

theorem time_decode (n : Nat) (ω : Source) : timedValue n ω =
    finiteValue (Concatenation.decode WalshSchedule.length WalshSchedule.length_pos n) ω := rfl

def prefixSum (n : Nat) (ω : Source) : ℤ :=
  Concatenation.prefixSum WalshSchedule.length WalshSchedule.length_pos (fun site => finiteValue site ω) n

theorem partial_eq_sum (n : Nat) (ω : Source) :
    prefixSum n ω = ∑ i ∈ Finset.range n, timedValue i ω := by
  simp only [prefixSum, Concatenation.prefixSum, time_decode]

def levelTotal (k : Nat) (ω : Source) : ℤ :=
  ∑ site : LevelSite k, WalshLevel.value (offset k) site (ω k)

theorem partial_at_before (k : Nat) (ω : Source) :
    prefixSum (WalshSchedule.before k) ω = ∑ j ∈ Finset.range k, levelTotal j ω := by
  change Concatenation.prefixSum WalshSchedule.length WalshSchedule.length_pos
    (fun site => finiteValue site ω) (Concatenation.start WalshSchedule.length k) = _
  rw [Concatenation.partial_at_start]
  apply Finset.sum_congr rfl
  intro j _
  exact (siteEquiv j).symm.sum_comp (fun site => WalshLevel.value (offset j) site (ω j))

theorem partial_before_succ (k : Nat) (ω : Source) :
    prefixSum (WalshSchedule.before (k+1)) ω = prefixSum (WalshSchedule.before k) ω + levelTotal k ω := by
  rw [partial_at_before, partial_at_before, Finset.sum_range_succ]

def spike (k : Nat) (ω : Source) : Prop := ∃ r, (ω k).1 = offset k r

instance decidableSpike (k : Nat) (ω : Source) : Decidable (spike k ω) :=
  inferInstanceAs (Decidable (∃ r, (ω k).1 = offset k r))

/-- A level's total increment has an exact magnitude; at most one shifted
block can spike. The identity includes every sampled sign and address. -/
theorem increment_abs (k : Nat) (ω : Source) :
    |prefixSum (WalshSchedule.before (k+1)) ω - prefixSum (WalshSchedule.before k) ω| =
      if spike k ω then (2 : ℤ)^k else 0 := by
  classical
  rw [partial_before_succ, add_sub_cancel_left]
  exact WalshLevel.total_sum_abs (offset k) (offset_injective k) (ω k)

theorem spike_checkpoint (k : Nat) (ω : Source) (active : spike k ω) :
    (2 : ℤ)^k ≤ 2 * |prefixSum (WalshSchedule.before k) ω| ∨
      (2 : ℤ)^k ≤ 2 * |prefixSum (WalshSchedule.before (k+1)) ω| := by
  have triangle :
      |prefixSum (WalshSchedule.before (k+1)) ω - prefixSum (WalshSchedule.before k) ω| ≤
        |prefixSum (WalshSchedule.before (k+1)) ω| + |prefixSum (WalshSchedule.before k) ω| := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      abs_sub_le (prefixSum (WalshSchedule.before (k+1)) ω) 0
        (prefixSum (WalshSchedule.before k) ω)
  rw [increment_abs, ite_eq_left active] at triangle
  by_cases first : (2 : ℤ)^k ≤ 2 * |prefixSum (WalshSchedule.before k) ω|
  · exact Or.inl first
  · exact Or.inr (by linarith)

end Stochastic.WalshTimeline
