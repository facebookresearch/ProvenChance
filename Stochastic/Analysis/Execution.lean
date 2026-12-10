-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness
public import Stochastic.Analysis.SGD

@[expose] public section

namespace Stochastic

open MeasureTheory
open scoped ENNReal

/-- End-to-end deviation transfer for certified native mean execution. `none`
in the execution law represents sampling failure; a returned `none` represents
non-finite arithmetic. Only certified bad outcomes enter the bounded event. -/
theorem certifiedMean_execution_bound (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (ε : ℚ) (hε : 0 < ε)
    (seed : Probability Generator) (attempts : Nat) (δ : ENNReal)
    (h : LawEnvelope ((certifiedMean n hn m hm data).executionLaw seed attempts)
      (certifiedMean n hn m hm data).successLaw δ) :
    ((certifiedMean n hn m hm data).executionLaw seed attempts).measure
        (some '' {c | Numeric.bad (populationMean (fun i => (data i).rational)) ε c}) ≤
      ENNReal.ofReal (rationalDeviationBound (fun i => (data i).rational) n ε : ℝ) + δ := by
  apply Program.execution_bound _ seed attempts δ _ h
  rw [PMF.toMeasure_apply_eq_toOuterMeasure]
  exact certifiedMean_bound n hn m hm data ε hε

theorem SGD.certified_execution_bound (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (initial : Input.Number) (ε : ℚ) (hε : 0 < ε)
    (seed : Probability Generator) (attempts : Nat) (δ : ENNReal)
    (h : LawEnvelope ((SGD.certified n m hm data initial).executionLaw seed attempts)
      (SGD.certified n m hm data initial).successLaw δ) :
    ((SGD.certified n m hm data initial).executionLaw seed attempts).measure
        (some '' {c | Numeric.bad (populationMean (fun i => (data i).rational)) ε c}) ≤
      ENNReal.ofReal (rationalDeviationBound (fun i => (data i).rational) n ε : ℝ) + δ := by
  apply Program.execution_bound _ seed attempts δ _ h
  rw [PMF.toMeasure_apply_eq_toOuterMeasure]
  exact SGD.certified_bound n hn m hm data initial ε hε

end Stochastic
