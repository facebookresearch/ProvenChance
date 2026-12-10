-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.Runtime
@[expose] public section
namespace Stochastic.WatermarkWindow
open MeasureTheory
open scoped ENNReal

/-- The customary half-norm probability TV controls complete token histories
by the actual evicted-context-repeat probability, without a vocabulary factor. -/
theorem Plan.model_tv {C : Nat} {Token : Type} [MeasurableSpace (List Token)]
    [MeasurableSingletonClass (List Token)] (plan : Plan C Token) :
    tvDist ((EntropyVector.seedProgram plan.words).law.map plan.generate).toMeasure
      (modelOutput plan.horizon plan.window plan.context plan.kernel
        (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive)).toMeasure/2 ≤
      ((EntropyVector.seedProgram plan.words).law.toOuterMeasure
        {source | escape plan.horizon plan.window plan.context plan.kernel (@binaryKey plan.words C source)=true}).toReal := by
  let error := (EntropyVector.seedProgram plan.words).law.toOuterMeasure
    {source | escape plan.horizon plan.window plan.context plan.kernel (@binaryKey plan.words C source)=true}
  have finite : error≠∞ := ne_of_lt ((LawApproximation.probability_le_one _ _).trans_lt (by simp))
  apply LawApproximation.probability_tv_le _ ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal finite]
  exact plan.model_bound

/-- A separately proved kernel approximation composes additively once with
the whole window escape event, for every output event and full-history TV. -/
theorem Plan.total_model_tv {C : Nat} {Token : Type} [MeasurableSpace (List Token)]
    [MeasurableSingletonClass (List Token)] (plan : Plan C Token)
    (target : PMF (List Token)) (kernelError : ℝ) (nonnegative : 0≤kernelError)
    (kernelBound : LawApproximation
      (modelOutput plan.horizon plan.window plan.context plan.kernel
        (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive)) target 1
      (ENNReal.ofReal kernelError)) :
    tvDist ((EntropyVector.seedProgram plan.words).law.map plan.generate).toMeasure target.toMeasure/2 ≤
      ((EntropyVector.seedProgram plan.words).law.toOuterMeasure
        {source | escape plan.horizon plan.window plan.context plan.kernel (@binaryKey plan.words C source)=true}).toReal+kernelError := by
  let error := (EntropyVector.seedProgram plan.words).law.toOuterMeasure
    {source | escape plan.horizon plan.window plan.context plan.kernel (@binaryKey plan.words C source)=true}
  have finite : error≠∞ := ne_of_lt ((LawApproximation.probability_le_one _ _).trans_lt (by simp))
  have bound := plan.model_bound.trans kernelBound
  simp only [one_mul,mul_one] at bound
  apply LawApproximation.probability_tv_le _ (add_nonneg ENNReal.toReal_nonneg nonnegative)
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg nonnegative,ENNReal.ofReal_toReal finite]
  exact bound

/-- Hard cache bound of the executed interpreter, for every admitted source. -/
theorem Plan.cache_bound {C : Nat} {Token : Type} (plan : Plan C Token)
    (source : EntropyVector.Words plan.words) :
    (liveRun plan.window plan.context plan.kernel (@binaryKey plan.words C source)
      plan.horizon 0 initial.live).recent.length≤plan.window := by
  apply liveRun_cache_bound
  exact Nat.zero_le _

end Stochastic.WatermarkWindow
