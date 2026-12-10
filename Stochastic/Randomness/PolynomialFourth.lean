-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.PolynomialProcess
public import Stochastic.Statistics.LimitedFourth
public import Stochastic.Statistics.IIDFourth
public import Stochastic.Statistics.LinearMoments
public import Stochastic.Statistics.SharpRange

@[expose] public section

/-! Exact fourth moments and maximal fourth tails for the actual prime-field
degree-three counter. Four-wise independence is derived from its coefficient
law. The reference calculation handles arbitrary, possibly skewed data.
-/

namespace Stochastic.PolynomialGenerator

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {p : Nat} [Fact p.Prime]

noncomputable def centeredData (data : Fin p → ℝ) (i : Fin p) : ℝ := data i-populationMean data

noncomputable def populationFourth (data : Fin p → ℝ) : ℝ :=
  populationMean (fun i => (centeredData data i)^4)

theorem centered_data_mean (data : Fin p → ℝ) :
    (Program.uniform p (Nat.Prime.pos Fact.out)).expect (centeredData data) = 0 := by
  rw [Program.expect_eq_integral]
  unfold centeredData
  rw [Program.law_uniform,integral_sub (by stoch_integrability) (integrable_const _),
    uniform_expectation (Nat.Prime.pos Fact.out),integral_const]
  simp

theorem centered_data_second (data : Fin p → ℝ) :
    (Program.uniform p (Nat.Prime.pos Fact.out)).expect (fun i => (centeredData data i)^2) =
      populationVariance data := by
  rw [Program.expect_eq_integral,Program.law_uniform,uniform_expectation (Nat.Prime.pos Fact.out)]
  rfl

theorem centered_data_fourth (data : Fin p → ℝ) :
    (Program.uniform p (Nat.Prime.pos Fact.out)).expect (fun i => (centeredData data i)^4) =
      populationFourth data := by
  rw [Program.expect_eq_integral,Program.law_uniform,uniform_expectation (Nat.Prime.pos Fact.out)]
  rfl

theorem centered_marginal_moment (hp : 4 ≤ p) (data : Fin p → ℝ) (i : Nat) (hi : i < p) (j : Nat) :
    (∫ seed, (centeredObservation (k := 4) data i seed)^j ∂seedLaw 4) =
      (Program.uniform p (Nat.Prime.pos Fact.out)).expect (fun value => (centeredData data value)^j) := by
  simp only [centeredObservation,hi,↓reduceDIte]
  rw [Program.expect_eq_integral,Program.law_uniform,← index_measure (by decide : 1 ≤ 4) hp ⟨i,hi⟩]
  exact (integral_map
    (Measurable.of_discrete (f := fun seed : Fin 4 → Fin p => index seed ⟨i,hi⟩)).aemeasurable
    (Measurable.of_discrete (f := fun value : Fin p => (centeredData data value)^j)).aestronglyMeasurable).symm

theorem reference_marginal_moment {n : Nat} (data : Fin p → ℝ) (i : Fin n) (j : Nat) :
    (∫ values, (centeredData data (values i))^j ∂
      (Program.iid n (Program.uniform p (Nat.Prime.pos Fact.out))).law.toMeasure) =
      (Program.uniform p (Nat.Prime.pos Fact.out)).expect (fun value => (centeredData data value)^j) := by
  have hmap : (Program.iid n (Program.uniform p (Nat.Prime.pos Fact.out))).law.toMeasure.map
      (fun values : Fin n → Fin p => values i) = (Program.uniform p (Nat.Prime.pos Fact.out)).law.toMeasure := by
    rw [Program.law_iid_toMeasure]
    exact (measurePreserving_eval _ i).map_eq
  rw [Program.expect_eq_integral,← hmap]
  exact (integral_map
    (μ := (Program.iid n (Program.uniform p (Nat.Prime.pos Fact.out))).law.toMeasure)
    (φ := fun values : Fin n → Fin p => values i)
    (f := fun value : Fin p => (centeredData data value)^j) (measurable_pi_apply i).aemeasurable
    (Measurable.of_discrete (f := fun value : Fin p => (centeredData data value)^j)).aestronglyMeasurable).symm

/-- Full fourth moment of the finite counter prefix; no symmetry assumption
is imposed on the input data. -/
theorem terminal_fourth (hp : 4 ≤ p) (data : Fin p → ℝ) (n : Nat) (hn : n ≤ p) :
    (∫ seed, (RademacherMenshov.blockSum
      (fun i => centeredObservation (k := 4) data i seed) 0 n)^4 ∂seedLaw 4) =
      n*populationFourth data+3*(n : ℝ)*((n : ℝ)-1)*(populationVariance data)^2 := by
  let X (i : Fin n) := centeredObservation (k := 4) data i.val
  let marginal := Program.uniform p (Nat.Prime.pos Fact.out)
  let Y (i : Fin n) (values : Fin n → Fin p) := centeredData data (values i)
  have hX : LimitedIndependent 4 X (seedLaw 4) := by
    intro t sites distinct ht
    exact centered_limited_independent hp data t (fun i => (sites i).val)
      (Fin.val_injective.comp distinct) ht
  have hY : LimitedIndependent 4 Y (Program.iid n marginal).law.toMeasure := by
    intro t sites distinct _
    exact (Program.independent_iid_map n marginal (centeredData data) (Measurable.of_discrete)).precomp distinct
  have hm : ∀ (i : Fin n) (j : Nat), j ≤ 4 →
      (∫ seed, (X i seed)^j ∂seedLaw 4) =
        ∫ values, (Y i values)^j ∂(Program.iid n marginal).law.toMeasure := by
    intro i j _
    exact (centered_marginal_moment hp data i.val (i.isLt.trans_le hn) j).trans
      (reference_marginal_moment data i j).symm
  have htransfer := MomentPolynomial.weighted_sum_power_transfer (fun _ : Fin n => (1 : ℝ))
    hX hY (by decide : 4 ≤ 4) (fun _ => by stoch_integrability)
    (fun _ => by stoch_integrability) hm
  simp only [one_mul] at htransfer
  simp only [RademacherMenshov.blockSum,Nat.zero_add,Finset.sum_range]
  rw [htransfer,← Program.expect_eq_integral]
  change (Program.iid n marginal).expect (fun values => (IIDFourth.total (centeredData data) values)^4) = _
  rw [IIDFourth.fourth n marginal (centeredData data) (centered_data_mean data),
    centered_data_fourth,centered_data_second]

theorem maximum_fourth (hp : 4 ≤ p) (data : Fin p → ℝ) (n : Nat) (hn : n ≤ p) :
    (∫ seed, (LimitedMaximal.maximumPrefixSq
      (fun i => centeredObservation (k := 4) data i seed) 0 n)^2 ∂seedLaw 4) ≤
      8192*((n : ℝ)*populationVariance data)^2+
        8*(n*populationFourth data+3*(n : ℝ)*((n : ℝ)-1)*(populationVariance data)^2) := by
  have h := LimitedMaximal.maximum_fourth_moment (centered_four_wise hp data) 0 n
    (by stoch_integrability)
  simpa only [total_variance (by decide : 1 ≤ 4) hp,Nat.min_eq_left hn,terminal_fourth hp data n hn] using h

theorem maximal_fourth_tail (hp : 4 ≤ p) (data : Fin p → ℝ) (n : Nat) (hn : n ≤ p)
    (t : ℝ) (ht : 0 < t) :
    (seedLaw 4).real {seed | ∃ j : Nat, j ≤ n ∧ t ≤
      |RademacherMenshov.blockSum (fun i => centeredObservation (k := 4) data i seed) 0 j|} ≤
      (8192*((n : ℝ)*populationVariance data)^2+
        8*(n*populationFourth data+3*(n : ℝ)*((n : ℝ)-1)*(populationVariance data)^2))/t^4 := by
  have h := LimitedMaximal.maximal_fourth_tail (centered_four_wise hp data) 0 n
    (by stoch_integrability) t ht
  simpa only [total_variance (by decide : 1 ≤ 4) hp,Nat.min_eq_left hn,terminal_fourth hp data n hn] using h

end Stochastic.PolynomialGenerator
