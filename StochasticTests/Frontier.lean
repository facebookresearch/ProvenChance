-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic

@[expose] public section

namespace StochasticTests.Frontier

open Stochastic MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

example : (List.range 9).map Concentration.countEpoch = [0,1,1,2,2,2,2,3,3] := by decide

example (n : Nat) : (Concentration.stitchedMeanBoundary 1 (1/20) n)^2 ≤
    4*(Real.log 40+2*Real.log ((Concentration.countEpoch n : ℝ)+2))/(n+1 : Nat) := by
  have h := Concentration.stitchedMeanBoundary_sq_upper (c := 1) (by norm_num)
    (δ := 1/20) (by norm_num) (by norm_num) n
  norm_num at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The zero-proxy case uses exact equality rather than treating every
outcome as a bad event at the boundary of a closed zero-width interval. -/
example {α : Type*} [MeasurableSpace α] (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    (h : HasSubgaussianMGF (fun x => f x-∫ y, f y ∂p.measure) 0 p.measure) :
    ∀ᵐ tape ∂Tape.law p, ∀ n, Concentration.partialSum (Concentration.iidIncrement p f) n tape = 0 :=
  Concentration.iid_zero_variance p f hf h

example : ∀ᵐ path ∂((Optimization.GaussianOptimization.model (1/100)).trajectory
    (Optimization.GaussianOptimization.historyRate (1/10) (by norm_num)) (Probability.pure 1)).law,
    ∀ ε : ℝ, 0 < ε → ∀ N : Nat, ∃ n ≥ N, ‖Optimization.Nonconvex.gradient (path n)‖^2 < ε :=
  Optimization.GaussianOptimization.ae_stationarity (1/100) (1/10) (by norm_num) 1

/-- A negative Gaussian scale has the same squared variance and retains the
full finite trajectory correspondence. -/
example (n : Nat) :
    (Sampler.iterateLaw (Optimization.GaussianExecution.idealNext (1/10) (-2))
      (Optimization.GaussianExecution.idealNext_measurable (1/10) (-2))
      (Probability.pure (1,1)) n).measure =
    (((Optimization.GaussianOptimization.model (Optimization.GaussianExecution.noiseVariance (-2))).trajectory
      (Optimization.GaussianOptimization.historyRate (1/10) (by norm_num)) (Probability.pure 1)).law).map
        (Optimization.GaussianExecution.observed n) :=
  Optimization.GaussianExecution.iterateLaw_trajectory (1/10) (by norm_num) (-2) 1 n

example :
    (∫ x, |x| ∂(((Optimization.AbsoluteGaussian.model 1).trajectory
      (Optimization.constantRate (1/10) (by norm_num)) (Probability.pure 2)).randomPrefix
        1000 (by decide)).measure) ≤ 3/25 := by
  have h := Optimization.AbsoluteGaussian.randomized_risk 1 (1/10) (by norm_num) 2 1000 (by decide)
  norm_num at h
  exact h

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def medianData : Fin 3 → ℚ := ![1,3,8]

theorem median_precision :
    populationVariance (fun i => (medianData i : ℝ))/((3 : ℝ)*4^2) ≤ 1/4 := by
  norm_num [medianData, populationVariance, populationMean, Fin.sum_univ_three]

example : (PairwiseGenerator.blockSeedProgram (p := 3) 1).law.toMeasure {seeds |
    (4 : ℝ) ≤ |((PairwiseGenerator.medianEvaluate 1 MeanOps.rational 3 (by decide) medianData seeds : ℚ) : ℝ)-
      populationMean (fun i => (medianData i : ℝ))|} ≤ ENNReal.ofReal (Real.exp (-3/8)) := by
  have h := PairwiseGenerator.rational_median_bound
    1 3 (by decide) (by decide) medianData 4 (by norm_num) median_precision
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  simpa only [neg_div] using h

example (word : UInt64) : SplitMix.mixEquiv.symm (Generator.mix word) = word := by
  rw [← SplitMix.mixEquiv_apply]
  exact SplitMix.mixEquiv.symm_apply_apply word

example (n : Nat) : SplitMix.seedProgram.law.map (fun seed => (SplitMix.wordAt seed n).1) =
    SplitMix.seedProgram.law := SplitMix.word_law n

example : Verification.checkGraph #[.app 0 0] = false := by decide
example : Verification.checkGraph #[.const `f [], .nat 3, .app 0 1] = true := by decide

example (nodes : Array Verification.Node) (h : Verification.checkGraph nodes = true)
    (index : Fin nodes.size) : ∃ term, Verification.decodeGraph nodes nodes.size index.val = some term :=
  Verification.decodeGraph_some nodes (Verification.checkGraph_sound h) nodes.size index.val index.isLt index.isLt

example (nodes : Array Verification.Node) (witnesses : Array Lean.Expr)
    (hgraph : Verification.checkWitnessGraph nodes witnesses = true)
    (source exported : Lean.Expr) (index : Nat)
    (hs : Verification.checkRootWitness nodes witnesses source index = true)
    (he : Verification.checkRootWitness nodes witnesses exported index = true) :
    Verification.Term.ofLean source = Verification.Term.ofLean exported := by
  obtain ⟨term, hs, he⟩ := Verification.checked_source_export nodes witnesses hgraph source exported index hs he
  exact hs.trans he.symm

end StochasticTests.Frontier
