-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Numeric.UnitFloatUpMonotone
@[expose] public section

namespace Stochastic.Numeric.UnitFloatUp

/-- Upward rounding preserves the ordering of all admissible rational
probability bounds, including subnormals, zero and one. -/
theorem real_native_monotone (left right : Input) (h : left.rational ≤ right.rational) :
    IEEE.real (native left) ≤ IEEE.real (native right) := by
  rw [← IEEE.observed_cast,← IEEE.observed_cast,observed,observed]
  exact_mod_cast IEEEUnit.value_strictMono.monotone (code_monotone left right h)

end Stochastic.Numeric.UnitFloatUp

namespace Stochastic.WatermarkRefined
open Numeric

/-- The refined detector's actual upward-rounded output never exceeds the
previous even-moment output, for every source vector and every score. -/
theorem native_le_moment {W N : Nat} (points : Fin N → Fin BinaryGenerator.cardinal)
    (hN : 0<N) (m : Nat) (source : EntropyVector.Words W) :
    IEEE.real (native points hN m source) ≤
      IEEE.real (WatermarkMomentPValue.native N m hN (score points source)) := by
  apply UnitFloatUp.real_native_monotone
  exact min_le_right _ _

end Stochastic.WatermarkRefined

namespace Stochastic.WatermarkPolynomial
open Numeric

theorem refined_score_eq {Context : Type*} {n W : Nat} (plan : WatermarkDetector.Plan Context n)
    (source : EntropyVector.Words W) : WatermarkRefined.score (points plan) source=score plan source := by
  have h : (WatermarkRefined.score (points plan) source:ℝ)=(score plan source:ℝ) := by
    rw [WatermarkRefined.score_cast,score_cast]
  exact_mod_cast h

/-- The complete public refined execution is at least as tight as the legacy
execution for every key. The complete-tuple Gamma branch is identical. -/
theorem KeyPlan.refined_le_native {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (source : EntropyVector.Words W) : IEEE.real (plan.refinedNative source) ≤ IEEE.real (plan.native source) := by
  unfold KeyPlan.refinedNative KeyPlan.native
  split_ifs
  · exact le_rfl
  · have h := WatermarkRefined.native_le_moment (points plan.document) (by omega) plan.moment source
    rw [refined_score_eq] at h
    exact h

end Stochastic.WatermarkPolynomial

namespace Stochastic.WatermarkPolynomialIndexed
open Numeric

theorem refined_score_eq {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : WatermarkRefined.score (points plan) source=score plan source := by
  have h : (WatermarkRefined.score (points plan) source:ℝ)=(score plan source:ℝ) := by
    rw [WatermarkRefined.score_cast,score_cast]
  exact_mod_cast h

theorem refined_le_native {Context : Type*} {n W : Nat} (plan : Plan Context n W)
    (source : EntropyVector.Words W) : IEEE.real (refinedNative plan source) ≤ IEEE.real (native plan source) := by
  unfold refinedNative native
  split_ifs
  · exact le_rfl
  · have h := WatermarkRefined.native_le_moment (points plan) (by omega) plan.base.moment source
    rw [refined_score_eq] at h
    exact h

end Stochastic.WatermarkPolynomialIndexed
