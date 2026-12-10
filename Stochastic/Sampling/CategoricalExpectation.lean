-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalAST

@[expose] public section
namespace Stochastic.CategoricalDigits
open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

theorem Table.query_series_summable {M : Nat} (table : Table M) :
    Summable (fun depth => (table.active depth : ℝ)/(2:ℝ)^depth) := by
  have hg : Summable (fun depth : Nat => ((M-1:Nat):ℝ)/(2:ℝ)^depth) := by
    convert summable_geometric_two.mul_left ((M-1:Nat):ℝ) using 1
    funext depth
    simp only [div_eq_mul_inv,one_mul,inv_pow]
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun depth => ?_) hg
  apply div_le_div_of_nonneg_right
  · have hn : table.active depth ≤ M-1 := by have := table.active_bound depth; omega
    exact_mod_cast hn
  · positivity

noncomputable def Table.seriesCost {M : Nat} (table : Table M) : ℝ :=
  ∑' depth, (table.active depth : ℝ)/(2:ℝ)^depth

theorem Table.expectedQueries_tendsto {M : Nat} (table : Table M) :
    Tendsto table.expectedQueries atTop (𝓝 table.seriesCost) := by
  have he : table.expectedQueries = fun fuel => ∑ depth ∈ Finset.range fuel,
      (table.active depth : ℝ)/(2:ℝ)^depth := funext table.expectedQueries_series
  rw [he]
  exact table.query_series_summable.hasSum.tendsto_sum_nat

theorem Table.seriesCost_bound {M : Nat} (table : Table M) : table.seriesCost ≤ 2*((M-1:Nat):ℝ) := by
  have hg : Summable (fun depth : Nat => ((M-1:Nat):ℝ)/(2:ℝ)^depth) := by
    convert summable_geometric_two.mul_left ((M-1:Nat):ℝ) using 1
    funext depth
    simp only [div_eq_mul_inv,one_mul,inv_pow]
  have hle : ∀ depth, (table.active depth : ℝ)/(2:ℝ)^depth ≤ ((M-1:Nat):ℝ)/(2:ℝ)^depth := by
    intro depth
    apply div_le_div_of_nonneg_right
    · have hn : table.active depth ≤ M-1 := by have := table.active_bound depth; omega
      exact_mod_cast hn
    · positivity
  have hs := table.query_series_summable.tsum_le_tsum hle hg
  unfold Table.seriesCost
  refine hs.trans_eq ?_
  calc
    _ = ∑' depth : Nat, ((M-1:Nat):ℝ)*((1:ℝ)/2)^depth := by
      congr 1
      funext depth
      simp only [div_eq_mul_inv,one_mul,inv_pow]
    _ = _ := by rw [summable_geometric_two.tsum_mul_left,tsum_geometric_two,mul_comm]

theorem Table.observe_none_cost {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) (bits : Nat → Bool)
    (h : (table.observe fuel depth state bits).1 = none) :
    (table.observe fuel depth state bits).2 = fuel := by
  induction fuel generalizing depth state bits with
  | zero => rfl
  | succ fuel ih =>
    rw [table.observe_step] at h ⊢
    cases hc : table.childrenEquiv depth (state,bits 0) with
    | inl leaf =>
      rw [hc] at h
      contradiction
    | inr next =>
      rw [hc] at h
      change (table.observe fuel (depth+1) next (fun n => bits (n+1))).1 = none at h
      change (table.observe fuel (depth+1) next (fun n => bits (n+1))).2+1 = fuel+1
      rw [ih (depth+1) next (fun n => bits (n+1)) h]

theorem Table.observe_cost_mono_step {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) (bits : Nat → Bool) :
    (table.observe fuel depth state bits).2 ≤ (table.observe (fuel+1) depth state bits).2 := by
  induction fuel generalizing depth state bits with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [table.observe_step fuel,table.observe_step (fuel+1)]
    cases hc : table.childrenEquiv depth (state,bits 0) with
    | inl leaf => exact Nat.le_refl _
    | inr next => exact Nat.add_le_add_right (ih (depth+1) next (fun n => bits (n+1))) 1

theorem Table.prefix_cost_monotone {M : Nat} (table : Table M) (bits : Nat → Bool) :
    Monotone (fun fuel => (table.prefixRun fuel bits).2) :=
  monotone_nat_of_le_succ (fun fuel => table.observe_cost_mono_step fuel 0 _ bits)

/-- The number of bits actually queried on the one shared infinite path.
Divergence retains infinite cost rather than being removed by conditioning. -/
noncomputable def Table.queryCost {M : Nat} (table : Table M) (bits : Nat → Bool) : ENNReal :=
  ⨆ fuel : Nat, ((table.prefixRun fuel bits).2 : ENNReal)

theorem Table.prefix_cost_integral {M : Nat} (table : Table M) (fuel : Nat) :
    (∫⁻ bits, ((table.prefixRun fuel bits).2 : ENNReal) ∂FairBitStream.measure) =
      ENNReal.ofReal (table.expectedQueries fuel) := by
  let f : Option (Fin M) × Nat → ENNReal := fun result => (result.2 : ENNReal)
  have hf : Measurable f := (measurable_of_countable (fun n : Nat => (n : ENNReal))).comp measurable_snd
  change (∫⁻ bits, f (table.prefixRun fuel bits) ∂FairBitStream.measure) = _
  have hmap : FairBitStream.measure.map (table.prefixRun fuel) =
      (BitProgram.evaluation (table.sampler fuel)).law.toMeasure :=
    FairBitStream.run_law (table.sampler fuel)
  rw [← lintegral_map hf (table.measurable_prefixRun fuel),hmap]
  unfold Table.expectedQueries
  rw [Program.expect_eq_integral]
  have he : f = fun result => ENNReal.ofReal (result.2 : ℝ) := by
    funext result
    exact (ENNReal.ofReal_natCast result.2).symm
  rw [he]
  exact (ofReal_integral_eq_lintegral_ofReal (Program.integrable_law _ _)
    (Filter.Eventually.of_forall (fun result : Option (Fin M) × Nat => Nat.cast_nonneg result.2))).symm

theorem Table.queryCost_expectation {M : Nat} (table : Table M) :
    (∫⁻ bits, table.queryCost bits ∂FairBitStream.measure) = ENNReal.ofReal table.seriesCost := by
  unfold Table.queryCost
  have hf : ∀ fuel, Measurable (fun bits => ((table.prefixRun fuel bits).2 : ENNReal)) :=
    fun fuel => (measurable_of_countable (fun n : Nat => (n : ENNReal))).comp
      (table.measurable_prefixRun fuel).snd
  have hmCost : Monotone (fun fuel bits => ((table.prefixRun fuel bits).2 : ENNReal)) :=
    fun n m hnm bits => by
      change ((table.prefixRun n bits).2 : ENNReal) ≤ ((table.prefixRun m bits).2 : ENNReal)
      exact_mod_cast (show (table.prefixRun n bits).2 ≤ (table.prefixRun m bits).2 from table.prefix_cost_monotone bits hnm)
  rw [lintegral_iSup (μ := FairBitStream.measure) hf hmCost]
  simp_rw [table.prefix_cost_integral]
  have hm : Monotone (fun fuel => ENNReal.ofReal (table.expectedQueries fuel)) := by
    intro n m hnm
    change ENNReal.ofReal (table.expectedQueries n) ≤ ENNReal.ofReal (table.expectedQueries m)
    rw [← table.prefix_cost_integral n,← table.prefix_cost_integral m]
    exact lintegral_mono (fun bits => by exact_mod_cast table.prefix_cost_monotone bits hnm)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hm)
    (ENNReal.tendsto_ofReal table.expectedQueries_tendsto)

theorem Table.queryCost_of_accepted {M : Nat} (table : Table M) (fuel : Nat)
    (bits : Nat → Bool) (h : (table.prefixRun fuel bits).1 ≠ none) :
    table.queryCost bits = ((table.prefixRun fuel bits).2 : ENNReal) := by
  unfold Table.queryCost
  apply le_antisymm
  · apply iSup_le
    intro budget
    by_cases hb : budget ≤ fuel
    · exact_mod_cast table.prefix_cost_monotone bits hb
    · rw [table.prefixRun_refines_le (Nat.le_of_lt (Nat.lt_of_not_ge hb)) bits h]
  · exact le_iSup (fun budget => ((table.prefixRun budget bits).2 : ENNReal)) fuel

theorem Table.queryCost_of_divergence {M : Nat} (table : Table M) (bits : Nat → Bool)
    (h : table.outcome bits = none) : table.queryCost bits = ∞ := by
  have hn := (table.outcome_none_iff bits).mp h
  have he : (fun fuel => ((table.prefixRun fuel bits).2 : ENNReal)) = fun fuel : Nat => (fuel : ENNReal) := by
    funext fuel
    have hc : (table.prefixRun fuel bits).2 = fuel := table.observe_none_cost fuel 0 _ bits (hn fuel)
    rw [hc]
  unfold Table.queryCost
  rw [he]
  exact tendsto_nhds_unique (tendsto_atTop_iSup (fun n m hnm => by exact_mod_cast hnm))
    ENNReal.tendsto_nat_nhds_top

theorem Table.queryCost_finite_expectation {M : Nat} (table : Table M) :
    (∫⁻ bits, table.queryCost bits ∂FairBitStream.measure) < ∞ := by
  rw [table.queryCost_expectation]
  exact ENNReal.ofReal_lt_top

end Stochastic.CategoricalDigits
