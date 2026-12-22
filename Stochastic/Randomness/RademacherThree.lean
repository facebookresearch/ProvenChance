-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.EntropyBits
public import Stochastic.Randomness.LimitedMoments
public import Stochastic.Expectation
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Stochastic.RademacherThree
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- For unit signs, the first three mixed moments determine every joint
law of at most three distinct coordinates. Repeated odd moments are included. -/
structure Moments {Ω ι : Type*} (p : Program Ω) (X : ι → Ω → ℝ) : Prop where
  unit : ∀ i ω, X i ω * X i ω = 1
  mean : ∀ i, p.expect (X i) = 0
  pair : ∀ i j, i ≠ j → p.expect (fun ω => X i ω * X j ω) = 0
  triple : ∀ i j k, p.expect (fun ω => X i ω * X j ω * X k ω) = 0

noncomputable def sign (bit : Bool) : ℝ := if bit then -1 else 1

noncomputable def output {Ω ι : Type*} (X : ι → Ω → ℝ) (i : ι) (ω : Ω) : Bool := by
  classical
  exact decide (X i ω = -1)

variable {Ω ι : Type*} (p : Program Ω) (X : ι → Ω → ℝ) (moments : Moments p X)
include moments

theorem output_eq_iff (i : ι) (ω : Ω) (bit : Bool) :
    output X i ω = bit ↔ X i ω = sign bit := by
  classical
  rcases mul_self_eq_one_iff.mp (moments.unit i ω) with positive | negative
  · cases bit <;> norm_num [output, sign, positive]
  · cases bit <;> norm_num [output, sign, negative]

theorem output_sign (i : ι) (ω : Ω) : sign (output X i ω) = X i ω := by
  exact ((output_eq_iff p X moments i ω (output X i ω)).mp rfl).symm

theorem point_indicator (i : ι) (ω : Ω) (bit : Bool) :
    (if X i ω = sign bit then (1 : ℝ) else 0) = (1 + sign bit * X i ω)/2 := by
  classical
  rcases mul_self_eq_one_iff.mp (moments.unit i ω) with positive | negative
  · cases bit <;> norm_num [sign, positive]
  · cases bit <;> norm_num [sign, negative]

theorem one_point (i : ι) (bit : Bool) :
    p.expect (fun ω => if X i ω = sign bit then (1 : ℝ) else 0) = 1/2 := by
  have expansion (ω : Ω) : (1 + sign bit * X i ω)/2 = 1/2 + (sign bit/2) * X i ω := by
    ring
  simp_rw [point_indicator p X moments, expansion]
  simp only [Program.expect_add, Program.expect_const, Program.expect_mul,
    moments.mean, mul_zero, add_zero]

theorem two_point (i j : ι) (different : i ≠ j) (a b : Bool) :
    p.expect (fun ω => if X i ω = sign a ∧ X j ω = sign b then (1 : ℝ) else 0) = 1/4 := by
  classical
  have factors (ω : Ω) :
      (if X i ω = sign a ∧ X j ω = sign b then (1 : ℝ) else 0) =
        (if X i ω = sign a then (1 : ℝ) else 0) *
          (if X j ω = sign b then (1 : ℝ) else 0) := by
    by_cases first : X i ω = sign a <;> by_cases second : X j ω = sign b <;> simp [first, second]
  have expansion (ω : Ω) :
      ((1 + sign a * X i ω)/2) * ((1 + sign b * X j ω)/2) =
        1/4 + (sign a/4) * X i ω + (sign b/4) * X j ω +
          (sign a*sign b/4) * (X i ω*X j ω) := by ring
  simp_rw [factors, point_indicator p X moments, expansion]
  simp only [Program.expect_add, Program.expect_const, Program.expect_mul,
    moments.mean, moments.pair i j different, mul_zero, add_zero]

theorem three_point (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : Bool) :
    p.expect (fun ω => if X i ω = sign a ∧ X j ω = sign b ∧ X k ω = sign c
      then (1 : ℝ) else 0) = 1/8 := by
  classical
  have factors (ω : Ω) :
      (if X i ω = sign a ∧ X j ω = sign b ∧ X k ω = sign c then (1 : ℝ) else 0) =
        (if X i ω = sign a then (1 : ℝ) else 0) *
          (if X j ω = sign b then (1 : ℝ) else 0) *
            (if X k ω = sign c then (1 : ℝ) else 0) := by
    by_cases first : X i ω = sign a <;> by_cases second : X j ω = sign b <;>
      by_cases third : X k ω = sign c <;> simp [first, second, third]
  have expansion (ω : Ω) :
      ((1 + sign a * X i ω)/2) * ((1 + sign b * X j ω)/2) * ((1 + sign c * X k ω)/2) =
        1/8 + (sign a/8) * X i ω + (sign b/8) * X j ω + (sign c/8) * X k ω +
          (sign a*sign b/8) * (X i ω*X j ω) +
          (sign a*sign c/8) * (X i ω*X k ω) +
          (sign b*sign c/8) * (X j ω*X k ω) +
          (sign a*sign b*sign c/8) * (X i ω*X j ω*X k ω) := by ring
  simp_rw [factors, point_indicator p X moments, expansion]
  simp only [Program.expect_add, Program.expect_const, Program.expect_mul,
    moments.mean, moments.pair i j hij, moments.pair i k hik, moments.pair j k hjk,
    moments.triple, mul_zero, add_zero]

omit moments

theorem point_mass_real {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
    (q : Program α) (a : α) :
    (q.law a).toReal = q.expect (fun x => if x = a then (1 : ℝ) else 0) := by
  classical
  have indicator : (fun x => if x = a then (1 : ℝ) else 0) =
      ({a} : Set α).indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
  rw [Program.expect_eq_integral, indicator, integral_indicator_const (1 : ℝ)
    (measurableSet_singleton a), smul_eq_mul, mul_one, measureReal_def,
    PMF.toMeasure_apply_singleton q.law a (measurableSet_singleton a)]

include moments

theorem output_mass (i : ι) (bit : Bool) :
    p.law.map (output X i) bit = (2 : ℝ≥0∞)⁻¹ := by
  apply (ENNReal.toReal_eq_toReal_iff' ((p.law.map (output X i)).apply_ne_top bit) (by finiteness)).mp
  rw [← Program.law_map, point_mass_real, Program.expect_map]
  simp_rw [output_eq_iff p X moments]
  rw [one_point p X moments]
  norm_num

/-- Equality of the complete selected joint law, including the empty tuple. -/
theorem tuple_law {t : Nat} (sites : Fin t → ι) (distinct : Function.Injective sites) (budget : t ≤ 3) :
    p.law.map (fun ω i => output X (sites i) ω) = (EntropyBits.bitProgram t).law := by
  classical
  interval_cases t
  · ext bits
    have same (ω : Ω) : bits = (fun i : Fin 0 => output X (sites i) ω) := Subsingleton.elim _ _
    rw [PMF.map_apply, EntropyBits.bit_mass, pow_zero]
    trans (∑' ω, p.law ω)
    · apply tsum_congr
      intro ω
      exact ite_eq_left (same ω)
    · exact PMF.tsum_coe p.law
  · ext bits
    apply (ENNReal.toReal_eq_toReal_iff'
      ((p.law.map (fun ω i => output X (sites i) ω)).apply_ne_top bits)
      ((EntropyBits.bitProgram 1).law.apply_ne_top bits)).mp
    rw [EntropyBits.bit_mass, ← Program.law_map, point_mass_real, Program.expect_map]
    have equation (ω : Ω) :
        (fun i : Fin 1 => output X (sites i) ω) = bits ↔ output X (sites 0) ω = bits 0 := by
      constructor
      · intro equal; exact congrFun equal 0
      · intro equal; funext i; fin_cases i; exact equal
    simp_rw [equation, output_eq_iff p X moments]
    rw [one_point p X moments]
    norm_num
  · ext bits
    apply (ENNReal.toReal_eq_toReal_iff'
      ((p.law.map (fun ω i => output X (sites i) ω)).apply_ne_top bits)
      ((EntropyBits.bitProgram 2).law.apply_ne_top bits)).mp
    rw [EntropyBits.bit_mass, ← Program.law_map, point_mass_real, Program.expect_map]
    have equation (ω : Ω) : (fun i : Fin 2 => output X (sites i) ω) = bits ↔
        output X (sites 0) ω = bits 0 ∧ output X (sites 1) ω = bits 1 := by
      constructor
      · intro equal; exact ⟨congrFun equal 0, congrFun equal 1⟩
      · intro equal
        funext i
        fin_cases i
        · exact equal.1
        · exact equal.2
    simp_rw [equation, output_eq_iff p X moments]
    rw [two_point p X moments (sites 0) (sites 1)
      (fun equal => (by decide : (0 : Fin 2) ≠ 1) (distinct equal))]
    norm_num
  · ext bits
    apply (ENNReal.toReal_eq_toReal_iff'
      ((p.law.map (fun ω i => output X (sites i) ω)).apply_ne_top bits)
      ((EntropyBits.bitProgram 3).law.apply_ne_top bits)).mp
    rw [EntropyBits.bit_mass, ← Program.law_map, point_mass_real, Program.expect_map]
    have equation (ω : Ω) : (fun i : Fin 3 => output X (sites i) ω) = bits ↔
        output X (sites 0) ω = bits 0 ∧ output X (sites 1) ω = bits 1 ∧
          output X (sites 2) ω = bits 2 := by
      constructor
      · intro equal; exact ⟨congrFun equal 0, congrFun equal 1, congrFun equal 2⟩
      · intro equal
        funext i
        fin_cases i
        · exact equal.1
        · exact equal.2.1
        · exact equal.2.2
    simp_rw [equation, output_eq_iff p X moments]
    rw [three_point p X moments (sites 0) (sites 1) (sites 2)
      (fun equal => (by decide : (0 : Fin 3) ≠ 1) (distinct equal))
      (fun equal => (by decide : (0 : Fin 3) ≠ 2) (distinct equal))
      (fun equal => (by decide : (1 : Fin 3) ≠ 2) (distinct equal))]
    norm_num

variable [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

theorem tuple_independent {t : Nat} (sites : Fin t → ι) (distinct : Function.Injective sites)
    (budget : t ≤ 3) :
    iIndepFun (fun i ω => output X (sites i) ω) p.law.toMeasure := by
  have marginal (i : Fin t) : p.law.toMeasure.map (output X (sites i)) = Program.coin.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (Measurable.of_discrete)]
    apply congrArg PMF.toMeasure
    ext bit
    rw [output_mass p X moments, EntropyBits.coin_mass]
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun _ => (Measurable.of_discrete).aemeasurable)).mpr
  rw [PMF.toMeasure_map _ _ (Measurable.of_discrete), tuple_law p X moments sites distinct budget,
    EntropyBits.bitProgram, Program.law_iid_toMeasure]
  exact congrArg Measure.pi (funext fun i => (marginal i).symm)

theorem limited_output : LimitedIndependent 3 (output X) p.law.toMeasure := by
  intro t sites distinct budget
  exact tuple_independent p X moments sites distinct budget

theorem limited_real : LimitedIndependent 3 X p.law.toMeasure := by
  have independent := (limited_output p X moments).comp (fun _ => sign) (fun _ => Measurable.of_discrete)
  have recovered : (fun i => sign ∘ output X i) = X := by
    funext i ω
    exact output_sign p X moments i ω
  rw [recovered] at independent
  exact independent

end Stochastic.RademacherThree
