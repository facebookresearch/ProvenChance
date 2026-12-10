-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.CLI

@[expose] public section

namespace Stochastic.CLI

open MeasureTheory
open scoped ENNReal

theorem selectFixed_reference {α : Type*} (backend : Backend) (algorithm : Algorithm)
    (meanReference sgdReference : α → ℚ) (meanNative sgdNative : α → Numeric.Total)
    (hsgd : ∀ seed, sgdReference seed = meanReference seed)
    (hmeanNative : ∀ seed, (meanNative seed).reference = meanReference seed)
    (hsgdNative : ∀ seed, (sgdNative seed).reference = meanReference seed) (seed : α) :
    (selectFixed backend algorithm meanReference sgdReference meanNative sgdNative seed).reference =
      meanReference seed := by
  cases backend with
  | rational =>
      cases algorithm with
      | mean => rfl
      | sgd => exact hsgd seed
  | floating =>
      cases algorithm with
      | mean => exact hmeanNative seed
      | sgd => exact hsgdNative seed
  | certified =>
      cases algorithm with
      | mean => exact hmeanNative seed
      | sgd => exact hsgdNative seed

theorem finiteFixed_reference (config : Config) (observations : Dataset Input.Number) (seed : UInt64) :
    (finiteFixed config observations seed).reference =
      FiniteMean.reference config.samples config.horizon observations.values.size observations.nonempty
        (fun i => (observations.get i).rational) seed := by
  exact selectFixed_reference config.backend config.algorithm
    (FiniteMean.reference config.samples config.horizon observations.values.size observations.nonempty
      (fun i => (observations.get i).rational))
    (FiniteSGD.reference config.samples config.horizon observations.values.size observations.nonempty
      (fun i => (observations.get i).rational) config.initial.rational)
    (FiniteMean.evaluate config.samples config.horizon observations.values.size observations.nonempty observations.get)
    (FiniteSGD.evaluate config.samples config.horizon observations.values.size observations.nonempty observations.get config.initial)
    (FiniteSGD.reference_mean config.samples config.positive config.horizon observations.values.size observations.nonempty
      (fun i => (observations.get i).rational) config.initial.rational)
    (FiniteMean.evaluate_reference config.samples config.horizon observations.values.size observations.nonempty observations.get)
    (FiniteSGD.evaluate_reference config.samples config.positive config.horizon observations.values.size observations.nonempty
      observations.get config.initial) seed

/-- This theorem is about the function called by the actual CLI branch for
every backend and both fixed-horizon algorithms. -/
theorem finiteFixed_bound (config : Config) (observations : Dataset Input.Number)
    (ε : ℚ) (hε : 0 < ε) :
    SplitMix.seedProgram.law.toOuterMeasure {seed |
      Numeric.Total.bad (rationalPopulationMean (fun i => (observations.get i).rational))
        (ε + FiniteMean.bias observations.values.size observations.nonempty
          (fun i => (observations.get i).rational)) (finiteFixed config observations seed)} ≤
      ENNReal.ofReal (FiniteMean.probabilityBound config.samples observations.values.size observations.nonempty
        (fun i => (observations.get i).rational) ε : ℝ) := by
  exact Numeric.statistical_bound SplitMix.seedProgram.law (finiteFixed config observations)
    (FiniteMean.reference config.samples config.horizon observations.values.size observations.nonempty
      (fun i => (observations.get i).rational)) _ _ _ (finiteFixed_reference config observations)
    (FiniteMean.reference_bound config.samples config.positive config.horizon _ _ _ ε hε)

theorem selectStopped_reference {α : Type*} (backend : Backend) (reference : α → Stopped (Nat × ℚ))
    (native : α → FiniteSGD.StoppedResult)
    (h : ∀ seed, (native seed).result.reference = (reference seed).value.2 ∧
      (native seed).steps = (reference seed).steps ∧ (native seed).halted = (reference seed).halted) (seed : α) :
    (selectStopped backend reference native seed).result.reference = (reference seed).value.2 ∧
      (selectStopped backend reference native seed).steps = (reference seed).steps ∧
      (selectStopped backend reference native seed).halted = (reference seed).halted := by
  cases backend with
  | rational => exact ⟨rfl, rfl, rfl⟩
  | floating => exact h seed
  | certified => exact h seed

theorem finiteStopped_reference (config : Config) (observations : Dataset Input.Number)
    (tolerance : ℚ) (seed : UInt64) :
    (finiteStopped config observations tolerance seed).result.reference =
        (FiniteSGD.referenceUntil config.samples config.horizon observations.values.size observations.nonempty
          (fun i => (observations.get i).rational) config.initial.rational tolerance seed).value.2 ∧
      (finiteStopped config observations tolerance seed).steps =
        (FiniteSGD.referenceUntil config.samples config.horizon observations.values.size observations.nonempty
          (fun i => (observations.get i).rational) config.initial.rational tolerance seed).steps ∧
      (finiteStopped config observations tolerance seed).halted =
        (FiniteSGD.referenceUntil config.samples config.horizon observations.values.size observations.nonempty
          (fun i => (observations.get i).rational) config.initial.rational tolerance seed).halted := by
  exact selectStopped_reference config.backend
    (FiniteSGD.referenceUntil config.samples config.horizon observations.values.size observations.nonempty
      (fun i => (observations.get i).rational) config.initial.rational tolerance)
    (FiniteSGD.evaluateUntil config.samples config.horizon observations.values.size observations.nonempty
      observations.get config.initial tolerance)
    (FiniteSGD.until_reference config.samples config.horizon observations.values.size observations.nonempty
      observations.get config.initial tolerance) seed

theorem finiteStopped_steps (config : Config) (observations : Dataset Input.Number)
    (tolerance : ℚ) (seed : UInt64) : (finiteStopped config observations tolerance seed).steps ≤ config.samples :=
  (finiteStopped_reference config observations tolerance seed).2.1.le.trans
    (FiniteSGD.referenceUntil_steps config.samples config.horizon _ _ _ config.initial.rational tolerance seed)

theorem finiteStopped_halted (config : Config) (observations : Dataset Input.Number)
    (tolerance : ℚ) (ht : 0 < tolerance) (seed : UInt64)
    (h : (finiteStopped config observations tolerance seed).halted = true) :
    |(finiteStopped config observations tolerance seed).result.represented -
      rationalPopulationMean (fun i => (observations.get i).rational)| <
        tolerance + (finiteStopped config observations tolerance seed).result.radius := by
  have hp := finiteStopped_reference config observations tolerance seed
  have hr := FiniteSGD.referenceUntil_halted config.samples config.horizon _ _ _
    config.initial.rational tolerance ht seed (hp.2.2.symm.trans h)
  apply (finiteStopped config observations tolerance seed).result.within
  exact (congrArg (fun value => |value - rationalPopulationMean (fun i => (observations.get i).rational)| < tolerance)
    hp.1).mpr hr

theorem finiteStopped_timeout_bound (config : Config) (observations : Dataset Input.Number) (tolerance : ℚ) :
    SplitMix.seedProgram.law.toOuterMeasure {seed | (finiteStopped config observations tolerance seed).halted = false} ≤
      ENNReal.ofReal (FiniteSGD.timeoutBound config.samples observations.values.size observations.nonempty
        (fun i => (observations.get i).rational) tolerance : ℝ) := by
  apply (OuterMeasure.mono _ ?_).trans
    (FiniteSGD.timeout_bound config.samples config.positive config.horizon _ _ _ config.initial.rational tolerance)
  intro seed hseed
  exact (finiteStopped_reference config observations tolerance seed).2.2.symm.trans hseed

theorem deviationBound_finite (config : Config) (observations : Dataset Input.Number) (ε : ℚ)
    (h : config.rng = .finiteSeed) :
    deviationBound config observations ε = FiniteMean.probabilityBound config.samples observations.values.size
      observations.nonempty (fun i => (observations.get i).rational) ε := by
  rw [deviationBound, h, ite_eq_left (show (RNG.finiteSeed == RNG.finiteSeed) = true from rfl)]

theorem timeoutBound_finite (config : Config) (observations : Dataset Input.Number) (tolerance : ℚ)
    (h : config.rng = .finiteSeed) :
    timeoutBound config observations tolerance = FiniteSGD.timeoutBound config.samples observations.values.size
      observations.nonempty (fun i => (observations.get i).rational) tolerance := by
  rw [timeoutBound, h, ite_eq_left (show (RNG.finiteSeed == RNG.finiteSeed) = true from rfl)]

/-- The displayed seed-specific error holds without any seed law. -/
theorem report_deviation (observations : Dataset Input.Number) (report : Report) :
    |(report.result.represented : ℝ) - (rationalPopulationMean (fun i => (observations.get i).rational) : ℝ)| =
      (report.result.targetError (rationalPopulationMean (fun i => (observations.get i).rational)) : ℝ) :=
  report.result.targetError_correct _

end Stochastic.CLI
