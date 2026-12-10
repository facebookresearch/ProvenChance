-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI.SourceGuarantees

@[expose] public section

namespace StochasticTests.SeedLaws

open Stochastic MeasureTheory
open scoped ENNReal BigOperators

def counts (value : Fin 4) : Nat :=
  match value.val with
  | 0 => 7
  | 1 => 2
  | 2 => 1
  | _ => 0

def fourLaw : SparseLaw (Fin 4) :=
  SparseLaw.ofCounts Finset.univ counts (by simp) (by decide)

theorem reference_mass (value : Fin 4) :
    (Program.uniform 4 (by decide)).law value = ENNReal.ofReal ((1 / 4 : ℚ) : ℝ) := by
  simp only [Program.law_uniform, uniformLaw_apply]
  have hfour : ENNReal.ofReal (4 : ℝ) = (4 : ENNReal) := by norm_num
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, hfour, one_div]

def fourCertificate (scale : ℚ) (hg : 0 ≤ scale) :
    LawCertificate fourLaw.pmf (Program.uniform 4 (by decide)).law :=
  fourLaw.certificate (Program.uniform 4 (by decide)).law scale (1 / 4) hg
    (by norm_num) reference_mass

theorem excess_zero : fourLaw.excess 0 (1 / 4) = 1 := by
  norm_num [fourLaw, SparseLaw.ofCounts, SparseLaw.excess, counts, Fin.sum_univ_succ]
theorem excess_half : fourLaw.excess (1 / 2) (1 / 4) = 13 / 20 := by
  norm_num [fourLaw, SparseLaw.ofCounts, SparseLaw.excess, counts, Fin.sum_univ_succ]
theorem excess_one : fourLaw.excess 1 (1 / 4) = 9 / 20 := by
  norm_num [fourLaw, SparseLaw.ofCounts, SparseLaw.excess, counts, Fin.sum_univ_succ]
theorem excess_two : fourLaw.excess 2 (1 / 4) = 1 / 5 := by
  norm_num [fourLaw, SparseLaw.ofCounts, SparseLaw.excess, counts, Fin.sum_univ_succ]
theorem excess_four : fourLaw.excess 4 (1 / 4) = 0 := by
  norm_num [fourLaw, SparseLaw.ofCounts, SparseLaw.excess, counts, Fin.sum_univ_succ]

/-- A smaller proposed slack fails the all-event contract, even though it
could pass checks against an unrepresentative subset of events. -/
theorem too_small_slack :
    ¬ LawApproximation fourLaw.pmf (Program.uniform 4 (by decide)).law 1
      (ENNReal.ofReal ((2 / 5 : ℚ) : ℝ)) := by
  intro h
  have hg : ENNReal.ofReal ((1 : ℚ) : ℝ) = 1 := by norm_num
  rw [← hg] at h
  have hx := fourLaw.excess_le_of_approximation _ 1 (1 / 4) (2 / 5)
    (by norm_num) (by norm_num) (by norm_num) reference_mass h
  rw [excess_one] at hx
  norm_num at hx

theorem point_mass_slack (seed : UInt64) :
    (SeedLaw.sparseCertificate (SparseLaw.pointMass seed) 1 (by norm_num)).slack =
      1 - SeedLaw.uniformAtomMass := by
  norm_num [SeedLaw.sparseCertificate, SparseLaw.excess, SparseLaw.pointMass,
    SparseLaw.ofCounts, SeedLaw.uniformAtomMass, UInt64.size]

def ascendingBytes : Entropy.Bytes := fun i => ⟨i.val, i.isLt.trans (by decide)⟩

/-- Independently specified endian fixture: byte 0 is the least significant. -/
theorem ascending_word : (Entropy.wordEquiv ascendingBytes).toNat = 506097522914230528 := by
  change (∑ i : Fin 8, i.val * 256 ^ i.val) = 506097522914230528
  norm_num [Fin.sum_univ_succ]

end StochasticTests.SeedLaws
