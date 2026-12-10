-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Source
public import Stochastic.Sampling.Speculative.AcceptanceError
@[expose] public section

namespace Stochastic.SpeculativeCertificate
open MeasureTheory
open scoped ENNReal

theorem exact_target {M : Nat} (pair : Speculative.Pair M) :
    pair.outputLaw=pair.target.pmf.map some := pair.outputLaw_exact

theorem finite_word_tv {M : Nat} (plan : Speculative.Plan M) :
    tvDist ((EntropyVector.seedProgram plan.words).law.map
      (fun words => (plan.runWords words).1.map Speculative.Outcome.output)).toMeasure
      (plan.pair.target.pmf.map some).toMeasure/2 ≤ (Speculative.budgetError M plan.fuel:ℝ) := plan.output_tv

theorem finite_word_acceptance {M : Nat} (plan : Speculative.Plan M) :
    |(plan.acceptanceLaw (some true)).toReal-((1-plan.pair.totalVariation:ℚ):ℝ)| ≤
      (Speculative.budgetError M plan.fuel:ℝ) := plan.acceptance_error

theorem actual_complete_read {M : Nat} (plan : Speculative.Plan M) (actual : PMF (Except String ByteArray))
    (scale slack : ENNReal) (source : LawApproximation actual (Speculative.referenceRead plan.words) scale slack) :
    LawApproximation (actual.map plan.readOutput) ((plan.pair.target.pmf.map some).map Except.ok) scale
      (slack+scale*ENNReal.ofReal (Speculative.budgetError M plan.fuel:ℝ)) := plan.actual_read_approx actual scale slack source

end Stochastic.SpeculativeCertificate
