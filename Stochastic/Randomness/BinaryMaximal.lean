-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryMoments
public import Stochastic.Statistics.PowerMaximal
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! One all-prefix event for the actual finite-key polynomial counter.
The complete W-word source gives moments through order 2W. Different fixed
observables and weights may be used at different sites. The bound is uniform
over the entire written prefix path, with no martingale hypothesis. -/

namespace Stochastic.BinaryMaximal

open MeasureTheory BinaryMoments RademacherMenshov
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable def series {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (weights : Fin N → ℝ)
    (source : EntropyVector.Words W) (index : Nat) : ℝ :=
  if h : index < N then weights ⟨index,h⟩*observable points data ⟨index,h⟩ source else 0

noncomputable def variance {N : Nat} (R weights : Fin N → ℝ) (index : Nat) : ℝ :=
  if h : index < N then weights ⟨index,h⟩^2*(R ⟨index,h⟩)^2 else 0

noncomputable def path {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (weights : Fin N → ℝ)
    (source : EntropyVector.Words W) (length : Nat) : ℝ :=
  blockSum (series points data weights source) 0 length

theorem series_measurable {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (weights : Fin N → ℝ) (index : Nat) :
    Measurable (fun source : EntropyVector.Words W => series points data weights source index) := by
  by_cases h : index < N
  · simp only [series,dite_eq_left h]
    exact (observable_measurable points data ⟨index,h⟩).const_mul _
  · simp only [series,dite_eq_right h]
    exact measurable_const

theorem path_measurable {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (weights : Fin N → ℝ) (length : Nat) :
    Measurable (fun source : EntropyVector.Words W => path points data weights source length) := by
  unfold path blockSum
  exact Finset.measurable_fun_sum (Finset.range length) (fun index _ => series_measurable points data weights _)

theorem variance_nonneg {N : Nat} (R weights : Fin N → ℝ) (index : Nat) :
    0 ≤ variance R weights index := by
  unfold variance
  split_ifs <;> positivity

def blockSite {N : Nat} (offset length : Nat) (hN : offset+length ≤ N) (i : Fin length) : Fin N :=
  ⟨offset+i.val,by omega⟩

theorem blockSite_injective {N : Nat} (offset length : Nat) (hN : offset+length ≤ N) :
    Function.Injective (blockSite offset length hN) := by
  intro i j h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

theorem finite_block (f : Nat → ℝ) (offset length : Nat) :
    blockSum f offset length = ∑ i : Fin length, f (offset+i.val) := by
  unfold blockSum
  exact Finset.sum_range (fun i => f (offset+i))

theorem series_block {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (weights : Fin N → ℝ)
    (source : EntropyVector.Words W) (offset length : Nat) (hN : offset+length ≤ N) :
    blockSum (series points data weights source) offset length =
      ∑ i : Fin length, weights (blockSite offset length hN i)*
        observable points data (blockSite offset length hN i) source := by
  rw [finite_block]
  apply Finset.sum_congr rfl
  intro i _
  rw [series,dite_eq_left (by omega : offset+i.val < N)]
  rfl

theorem variance_block {N : Nat} (R weights : Fin N → ℝ) (offset length : Nat) (hN : offset+length ≤ N) :
    blockSum (variance R weights) offset length =
      ∑ i : Fin length, weights (blockSite offset length hN i)^2*(R (blockSite offset length hN i))^2 := by
  rw [finite_block]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance,dite_eq_left (by omega : offset+i.val < N)]
  rfl

theorem path_increment {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (weights : Fin N → ℝ)
    (source : EntropyVector.Words W) (offset length : Nat) :
    path points data weights source (offset+length)-path points data weights source offset =
      blockSum (series points data weights source) offset length := by
  have h := blockSum_add (series points data weights source) 0 offset length
  simp only [Nat.zero_add] at h
  unfold path
  linarith

theorem interval_moment {W N m : Nat} (hm : 0 < m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hdata : ∀ i value, |data i value| ≤ R i) (weights : Fin N → ℝ)
    (offset length : Nat) (hN : offset+length ≤ N) :
    (EntropyVector.seedProgram W).expect
      (fun source => |path points data weights source (offset+length)-path points data weights source offset|^(2*m)) ≤
        (2*(6*(m : ℝ))^m)*(blockSum (variance R weights) offset length)^m := by
  let site := blockSite offset length hN
  have hmoment := weighted_even_moment hm hmW hbudget (fun i => points (site i))
    (distinct.comp (blockSite_injective offset length hN)) (fun i => data (site i))
    (fun i => R (site i)) (fun i => hR (site i)) (fun i value => hdata (site i) value)
    (fun i => weights (site i))
  have hf : (fun source : EntropyVector.Words W =>
      |path points data weights source (offset+length)-path points data weights source offset|^(2*m)) =
        fun source => (∑ i : Fin length, weights (site i)*observable points data (site i) source)^(2*m) := by
    funext source
    rw [path_increment,series_block points data weights source offset length hN]
    simp only [site,pow_mul,sq_abs]
  rw [hf,variance_block R weights offset length hN]
  exact hmoment

theorem anytime_probability {W N m : Nat} (hm : 2 ≤ m) (hmW : m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (distinct : Function.Injective points)
    (data : Fin N → Fin BinaryGenerator.cardinal → ℝ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hdata : ∀ i value, |data i value| ≤ R i) (weights : Fin N → ℝ)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {source | ∃ k : Nat, k ≤ N ∧ threshold ≤ |path points data weights source k-path points data weights source 0|} ≤
        PowerMaximal.maximalCoefficient m*(2*(6*(m : ℝ))^m)*
          (blockSum (variance R weights) 0 N)^m/threshold^(2*m) := by
  exact PowerMaximal.anytime_probability_measurable (EntropyVector.seedProgram W)
    (path points data weights) (path_measurable points data weights) m N hm
    (variance R weights) (variance_nonneg R weights) (2*(6*(m : ℝ))^m) (by positivity)
    (interval_moment (by omega) hmW hbudget points distinct data R hR hdata weights) threshold hthreshold

end Stochastic.BinaryMaximal
