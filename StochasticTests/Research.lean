-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Notation
public import Stochastic.Sampling.GaussianFloat
public import Stochastic.Randomness.Pairwise
public import Stochastic.Numeric.Loop
public import Stochastic.Failure
public import Stochastic.Optimization.L1
public import Stochastic.Optimization.Nonconvex
public import Stochastic.Analysis.MeanConcentration
public import Stochastic.Analysis.Stopping

@[expose] public section

namespace StochasticTests.Research

open Stochastic MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def sumSampler := compiled%
  let (x, q) ← Sampler.uniform 8 (by decide);
  let (y, r) ← Sampler.uniform 8 (by decide);
  return (x+y, q+r)
  satisfying (fun (exact : ℝ) (native : ℚ) => |(native : ℝ)-exact| ≤ 1/4)
  using (by
    intro exact native h
    dsimp only at h ⊢
    push_cast
    have ht := abs_add_le ((native.1 : ℝ)-exact.1) ((native.2 : ℝ)-exact.2)
    rw [show (native.1 : ℝ)-exact.1+((native.2 : ℝ)-exact.2) =
      ((native.1 : ℝ)+native.2)-(exact.1+exact.2) by ring] at ht
    norm_num at h
    linarith [h.1, h.2])

example : sumSampler.program =
    ((UnitUniform.implementation 8 (by decide)).pair (UnitUniform.implementation 8 (by decide))).map
      (fun qr => qr.1+qr.2) := rfl

example : True := by
  fail_if_success
    have _ := compiled%
      let (x, q) ← Sampler.uniform 8 (Nat.zero_lt_succ 7);
      return (x+q, q)
      satisfying (fun (_x : ℝ) (_q : ℚ) => True)
      using True.intro
  trivial

example : True := by
  fail_if_success
    have _ := compiled%
      let (x, q) ← Sampler.uniform 8 (Nat.zero_lt_succ 7);
      let (y, r) ← Sampler.uniform (Nat.floor x+1) (Nat.zero_lt_succ (Nat.floor x));
      return (x+y, q+r)
      satisfying (fun (_x : ℝ) (_q : ℚ) => True)
      using True.intro
  trivial

example : GaussianSampler.output #[] (1/4) (⟨1, by decide⟩ : Fin 3) = none := by decide
example : GaussianSampler.failureCount 3 #[] (1/4) = 3 := by decide
example : (GaussianSampler.implementation 3 (by decide) #[] (1/4)).law none = 1 := by
  rw [GaussianSampler.failure_mass]
  norm_num [show GaussianSampler.failureCount 3 #[] (1/4) = 3 by decide]
  exact ENNReal.div_self (by norm_num) (by finiteness)

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

example (i j : Fin 3) (h : i ≠ j) :
    IndepFun (fun seed => PairwiseGenerator.index seed i)
      (fun seed => PairwiseGenerator.index seed j) PairwiseGenerator.seedLaw :=
  PairwiseGenerator.independent i j h

example (data : Fin 3 → ℚ) (ε : ℝ) (hε : 0 < ε) :
    PairwiseGenerator.seedLaw {seed | ε ≤
      |((PairwiseGenerator.evaluate MeanOps.rational 3 (by decide) data seed : ℚ) : ℝ)-
        populationMean (fun i => (data i : ℝ))|} ≤
      ENNReal.ofReal (populationVariance (fun i => (data i : ℝ))/(3*ε^2)) := by
  simpa using PairwiseGenerator.rational_chebyshev 3 (by decide) (by decide) data ε hε

example (m d : Nat) (hm : 0 < m) (data : Fin m → Optimization.L1.RationalVector d)
    (rate : Nat → ℚ) (n : Nat) (initial : Optimization.L1.RationalVector d) :
    (Optimization.L1.run hm data rate n initial).map Optimization.L1.embed =
      (Optimization.L1.model hm (fun i => Optimization.L1.embed (data i))).run
        (fun k => (rate k : ℝ)) n (Optimization.L1.embed initial) :=
  Optimization.L1.run_map hm data rate n initial

example : ¬ ConvexOn ℝ Set.univ Optimization.Nonconvex.objective := Optimization.Nonconvex.not_convex

example :
    (Optimization.randomIterate Optimization.Nonconvex.rationalOracle
      (Optimization.Nonconvex.rationalStep (fun _ => (1/10 : ℚ))) 100 (by decide) 1).expect
      (fun q => (Optimization.Nonconvex.gradient (q : ℝ))^2) ≤ (1/4 : ℝ) := by
  have h := Optimization.Nonconvex.executable_stationarity (1/10) (by norm_num) 100 (by decide) 1
  norm_num [Optimization.Nonconvex.objective] at h
  exact h

/-- Separate IEEE decoding from rational normalization so both kernels can
check these fixtures without a monolithic decision reduction. -/
theorem tenth_unpack : (Float.ofBits 4591870180066957722).toModel.unpack =
    .finite .positive 7205759403792794 (-56) (by decide) := by
  rfl

theorem tenth_decoding : Numeric.rationalValue (Float.ofBits 4591870180066957722) =
    some (3602879701896397/36028797018963968) := by
  unfold Numeric.rationalValue
  rw [tenth_unpack]
  change some ((7205759403792794 : ℚ)/2^56) = some (3602879701896397/36028797018963968)
  norm_num

theorem fifth_unpack : (Float.ofBits 4596373779694328218).toModel.unpack =
    .finite .positive 7205759403792794 (-55) (by decide) := by
  rfl

theorem fifth_decoding : Numeric.rationalValue (Float.ofBits 4596373779694328218) =
    some (3602879701896397/18014398509481984) := by
  unfold Numeric.rationalValue
  rw [fifth_unpack]
  change some ((7205759403792794 : ℚ)/2^55) = some (3602879701896397/18014398509481984)
  norm_num

def tenth : Numeric.Budget.Value :=
  ⟨Float.ofBits 4591870180066957722, 3602879701896397/36028797018963968, tenth_decoding, 0, le_rfl⟩

def fifth : Numeric.Budget.Value :=
  ⟨Float.ofBits 4596373779694328218, 3602879701896397/18014398509481984, fifth_decoding, 0, le_rfl⟩

theorem rounded_sum_unpack :
    (Float.ofBits 4591870180066957722 + Float.ofBits 4596373779694328218).toModel.unpack =
      .finite .positive 5404319552844596 (-54) (by decide) := by
  rfl

theorem rounded_sum_decoding :
    Numeric.rationalValue (Float.ofBits 4591870180066957722 + Float.ofBits 4596373779694328218) =
      some (1351079888211149/4503599627370496) := by
  unfold Numeric.rationalValue
  rw [rounded_sum_unpack]
  change some ((5404319552844596 : ℚ)/2^54) = some (1351079888211149/4503599627370496)
  norm_num

example : Numeric.Budget.add ⟨0, le_rfl⟩ tenth fifth = none := by
  cases h : Numeric.Budget.add ⟨0, le_rfl⟩ tenth fifth with
  | none => rfl
  | some result =>
    obtain ⟨hlocal, _, hfloat⟩ := Numeric.Budget.finish_sound ⟨0, le_rfl⟩ _ _ _ _ result h
    have hd := result.decoding
    rw [hfloat] at hd
    change Numeric.rationalValue
      (Float.ofBits 4591870180066957722 + Float.ofBits 4596373779694328218) =
        some result.represented at hd
    rw [rounded_sum_decoding] at hd
    have hr : result.represented = 1351079888211149/4503599627370496 := (Option.some.inj hd).symm
    norm_num [hr, tenth, fifth] at hlocal
example : Numeric.rationalValue Float.inf = none := by decide

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration Nat ‹MeasurableSpace Ω›) (M : Nat → Ω → ℝ) (hM : Martingale M ℱ μ)
    (τ : Ω → WithTop Nat) (hτ : IsStoppingTime ℱ τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hUI : UniformIntegrable (fun n => stoppedValue M (OptionalStopping.truncate τ n)) 1 μ) :
    (∫ ω, stoppedValue M τ ω ∂μ) = ∫ ω, M 0 ω ∂μ :=
  (OptionalStopping.expectation_of_uniformIntegrable hM τ hτ hfinite hUI).2

end StochasticTests.Research
