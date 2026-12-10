-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalEntropy

@[expose] public section
namespace Stochastic.CategoricalDigits
open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

theorem finite_entropy_negMulLog {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (law : PMF α) :
    BitProgram.entropy law = ∑ value, Real.negMulLog (law value).toReal/Real.log 2 := by
  rw [BitProgram.entropy_sum]
  apply Finset.sum_congr rfl
  intro value _
  unfold BitProgram.information Real.negMulLog
  ring

theorem Table.prefix_entropy_tendsto {M : Nat} (table : Table M) :
    Tendsto (fun fuel => BitProgram.entropy (BitProgram.program (table.sampler fuel)).law)
      atTop (𝓝 table.entropy) := by
  have hn : Tendsto (fun fuel => Real.negMulLog
      (((BitProgram.program (table.sampler fuel)).law none).toReal)/Real.log 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.negMulLog_zero,zero_div] using
      ((Real.continuous_negMulLog.tendsto 0).comp table.failure_tendsto).div_const (Real.log 2)
  have hi : ∀ i : Fin M, Tendsto (fun fuel => Real.negMulLog
      (((BitProgram.program (table.sampler fuel)).law (some i)).toReal)/Real.log 2) atTop
      (𝓝 (Real.negMulLog (table.probability i)/Real.log 2)) := by
    intro i
    exact ((Real.continuous_negMulLog.tendsto (table.probability i)).comp (table.accepted_tendsto i)).div_const _
  have hs : ∀ s : Finset (Fin M), Tendsto (fun fuel => ∑ i ∈ s, Real.negMulLog
      (((BitProgram.program (table.sampler fuel)).law (some i)).toReal)/Real.log 2) atTop
      (𝓝 (∑ i ∈ s, Real.negMulLog (table.probability i)/Real.log 2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (hi i).add ih
  have he : (fun fuel => BitProgram.entropy (BitProgram.program (table.sampler fuel)).law) =
      (fun fuel => Real.negMulLog (((BitProgram.program (table.sampler fuel)).law none).toReal)/Real.log 2+
        ∑ i, Real.negMulLog (((BitProgram.program (table.sampler fuel)).law (some i)).toReal)/Real.log 2) := by
    funext fuel
    rw [finite_entropy_negMulLog,Fintype.sum_option]
  rw [he]
  simpa only [zero_add,Table.entropy,Real.negMulLog] using hn.add (hs Finset.univ)

theorem Table.seriesCost_entropy_lower {M : Nat} (table : Table M) :
    table.entropy ≤ table.seriesCost :=
  le_of_tendsto_of_tendsto' table.prefix_entropy_tendsto table.expectedQueries_tendsto
    (fun fuel => BitProgram.entropy_le_queries (table.sampler fuel))

/-- The usual sharp additive entropy window, proved for the executable DDG
query tree and its actual infinite-path cost, without conditioning on success. -/
theorem Table.entropy_window {M : Nat} (table : Table M) :
    table.entropy ≤ table.seriesCost ∧ table.seriesCost < table.entropy+2 :=
  ⟨table.seriesCost_entropy_lower,table.seriesCost_entropy_upper⟩

theorem Table.actual_cost_entropy_window {M : Nat} (table : Table M) :
    table.entropy ≤ (∫⁻ bits, table.queryCost bits ∂FairBitStream.measure).toReal ∧
      (∫⁻ bits, table.queryCost bits ∂FairBitStream.measure).toReal < table.entropy+2 := by
  rw [table.queryCost_expectation,ENNReal.toReal_ofReal (by
    unfold Table.seriesCost
    exact tsum_nonneg (fun _ => by positivity))]
  exact table.entropy_window

end Stochastic.CategoricalDigits
