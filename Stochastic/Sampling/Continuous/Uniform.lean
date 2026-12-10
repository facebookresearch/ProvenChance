-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.EntropyVector
public import Stochastic.Statistics.Range

@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ContinuousSampling

open scoped BigOperators ENNReal

/-- A typed finite draw uses the same 256-bit chunk as a continuous draw.
The bound on cardinality makes the conservative residue defect at most
2^-128; it is checked before any source read. -/
structure UniformPlan (count : Nat) : Type where
  positive : 0 < count
  bounded : count ≤ 2^127

namespace UniformPlan

def checked (count : Nat) : Option (UniformPlan count) :=
  if h : 0 < count ∧ count ≤ 2^127 then some ⟨h.1,h.2⟩ else none

/-- The executable radix conversion is an equivalence, including every bit
of all four words in their chronological little-endian order. -/
def seedEquiv : EntropyVector.Words 4 ≃ Fin (2^256) :=
  (Equiv.piCongrRight (fun _ : Fin 4 => SplitMix.finEquiv)).trans
    (Entropy.radixEquiv UInt64.size 4 (2^256) (by rfl))

def native {count : Nat} (plan : UniformPlan count) (words : EntropyVector.Words 4) : Fin count :=
  Residue.row count plan.positive (seedEquiv words).val

def program {count : Nat} (plan : UniformPlan count) : Program (Fin count) :=
  (EntropyVector.seedProgram 4).map plan.native

noncomputable def idealLaw {count : Nat} (plan : UniformPlan count) : PMF (Fin count) :=
  uniformLaw count plan.positive

theorem seed_law : (EntropyVector.seedProgram 4).law.map seedEquiv =
    uniformLaw (2^256) (by positivity) := by
  ext index
  rw [PairwiseGenerator.map_equiv_apply,EntropyVector.seed_mass,uniformLaw_apply,
    ← ENNReal.inv_pow,← Nat.cast_pow]
  rfl

theorem program_law {count : Nat} (plan : UniformPlan count) :
    plan.program.law = (EntropyVector.seedProgram 4).law.map plan.native := by
  rw [program,Program.law_map]

private theorem uniform_event (count : Nat) (positive : 0 < count) (event : Set (Fin count)) :
    (uniformLaw count positive).toOuterMeasure event =
      ENNReal.ofReal (rationalPopulationMean (event.indicator (fun _ => (1 : ℚ))) : ℝ) := by
  classical
  rw [rationalPopulationMean,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast positive),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      by_cases hi : i ∈ event <;> simp [hi])]
  rw [PMF.toOuterMeasure_apply,tsum_fintype,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ event <;> simp [hi,uniformLaw_apply]

private theorem residue_event (size count : Nat) (hs : 0 < size) (hc : 0 < count)
    (event : Set (Fin count)) :
    ((uniformLaw size hs).map (fun i => Residue.row count hc i.val)).toOuterMeasure event =
      ENNReal.ofReal (Residue.mean size count hc (event.indicator (fun _ => (1 : ℚ))) : ℝ) := by
  rw [PMF.toOuterMeasure_map_apply,uniform_event,Residue.mean_eq]
  rfl

/-- Both all-event directions for a finite residue draw. The reference is
exact finite uniform sampling, without treating a modulo operation as exact. -/
theorem residue_laws (size count : Nat) (hs : 0 < size) (hc : 0 < count) :
    LawApproximation ((uniformLaw size hs).map (fun i => Residue.row count hc i.val))
      (uniformLaw count hc) 1 (ENNReal.ofReal (2*(count : ℝ)/size)) ∧
    LawApproximation (uniformLaw count hc)
      ((uniformLaw size hs).map (fun i => Residue.row count hc i.val))
      1 (ENNReal.ofReal (2*(count : ℝ)/size)) := by
  classical
  have bound (event : Set (Fin count)) := Statistics.residue_bias_le size count hs hc
    (event.indicator (fun _ => (1 : ℚ))) 1 (by norm_num) (by
      intro i
      by_cases hi : i ∈ event <;> simp [hi])
  have nonnegative (event : Set (Fin count)) :
      0 ≤ rationalPopulationMean (event.indicator (fun _ => (1 : ℚ))) := by
    apply div_nonneg _ (Nat.cast_nonneg count)
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i ∈ event <;> simp [hi]
  have residue_nonnegative (event : Set (Fin count)) :
      0 ≤ Residue.mean size count hc (event.indicator (fun _ => (1 : ℚ))) := by
    rw [Residue.mean_eq]
    apply div_nonneg _ (Nat.cast_nonneg size)
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : Residue.row count hc i.val ∈ event <;>
      simp [Residue.expand,hi]
  constructor <;> constructor <;> intro event
  · rw [one_mul,residue_event size count hs hc event,uniform_event]
    rw [← ENNReal.ofReal_add (by exact_mod_cast nonnegative event) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := (abs_le.mp (bound event)).2
    simp only [mul_one] at h
    have hq : Residue.mean size count hc (event.indicator (fun _ => (1 : ℚ))) ≤
        rationalPopulationMean (event.indicator (fun _ => (1 : ℚ))) + 2*(count : ℚ)/size := by
      linarith
    have hcast := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hcast
    exact hcast
  · rw [one_mul,uniform_event,residue_event size count hs hc event]
    rw [← ENNReal.ofReal_add (by exact_mod_cast residue_nonnegative event) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := (abs_le.mp (bound event)).1
    simp only [mul_one] at h
    have hq : rationalPopulationMean (event.indicator (fun _ => (1 : ℚ))) ≤
        Residue.mean size count hc (event.indicator (fun _ => (1 : ℚ))) + 2*(count : ℚ)/size := by
      linarith
    have hcast := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hcast
    exact hcast

theorem laws {count : Nat} (plan : UniformPlan count) :
    LawApproximation plan.program.law plan.idealLaw 1 (ENNReal.ofReal (1/2^128)) ∧
    LawApproximation plan.idealLaw plan.program.law 1 (ENNReal.ofReal (1/2^128)) := by
  have hnative : plan.program.law =
      (uniformLaw (2^256) (by positivity)).map (fun i => Residue.row count plan.positive i.val) := by
    rw [program_law,← seed_law,PMF.map_comp]
    rfl
  have h := residue_laws (2^256) count (by positivity) plan.positive
  have hsmall : ENNReal.ofReal (2*(count : ℝ)/(2^256 : Nat)) ≤ ENNReal.ofReal (1/2^128) := by
    apply ENNReal.ofReal_le_ofReal
    have hc : (count : ℝ) ≤ 2^127 := by exact_mod_cast plan.bounded
    norm_num
    linarith
  rw [hnative]
  constructor <;> constructor <;> intro event
  · exact (h.1.event_bound event).trans (add_le_add le_rfl hsmall)
  · exact (h.2.event_bound event).trans (add_le_add le_rfl hsmall)

end UniformPlan
end Stochastic.ContinuousSampling
