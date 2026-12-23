-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.WordCircuit
public import Stochastic.Randomness.EntropyVector
@[expose] public section

namespace Stochastic.ComputationalSource

noncomputable def acceptance {W R : Nat} (source : PMF (EntropyVector.Words W))
    (code : WordCircuit.Code W R) : ℝ := ((source.map code.run) true).toReal

/-- Computational indistinguishability for the explicitly bounded word
machine. Both execution work and program description are bounded by `time`.
An arbitrary Boolean function is not automatically an admissible test. -/
def Close {W : Nat} (actual ideal : PMF (EntropyVector.Words W))
    (time : Nat) (advantage : ℝ) : Prop :=
  ∀ (registers : Nat) (code : WordCircuit.Code W registers), code.cost ≤ time →
    |acceptance actual code - acceptance ideal code| ≤ advantage

/-- Statistical upper bounds transfer to the same bounded executable test. -/
theorem transfer {W R : Nat} (actual ideal : PMF (EntropyVector.Words W))
    (time : Nat) (advantage bound : ℝ) (secure : Close actual ideal time advantage)
    (code : WordCircuit.Code W R) (cost : code.cost ≤ time)
    (ideal_bound : acceptance ideal code ≤ bound) :
    acceptance actual code ≤ bound + advantage := by
  have gap := secure R code cost
  have direction := le_abs_self (acceptance actual code - acceptance ideal code)
  linarith

/-- The reduction retains the actual algorithm and failure predicate. Its
cost certificate is a code equality, rather than an asserted unit cost for
an arbitrary evaluator. -/
theorem transfer_algorithm {W R : Nat} {α : Type*}
    (actual ideal : PMF (EntropyVector.Words W)) (algorithm : EntropyVector.Words W → α)
    (failure : α → Bool) (code : WordCircuit.Code W R)
    (implementation : code.run = fun words => failure (algorithm words))
    (time : Nat) (advantage bound : ℝ) (secure : Close actual ideal time advantage)
    (cost : code.cost ≤ time)
    (ideal_bound : ((ideal.map (fun words => failure (algorithm words))) true).toReal ≤ bound) :
    ((actual.map (fun words => failure (algorithm words))) true).toReal ≤ bound + advantage := by
  have result := transfer actual ideal time advantage bound secure code cost
    (by simpa only [acceptance, implementation] using ideal_bound)
  simpa only [acceptance, implementation] using result

/-- The same source defect is charged once for the complete failure test,
independently of the number of random words processed internally. -/
theorem reference_transfer {W R : Nat} {α : Type*}
    (source : PMF (EntropyVector.Words W)) (algorithm : EntropyVector.Words W → α)
    (failure : α → Bool) (code : WordCircuit.Code W R)
    (implementation : code.run = fun words => failure (algorithm words))
    (time : Nat) (advantage bound : ℝ)
    (secure : Close source (EntropyVector.seedProgram W).law time advantage)
    (cost : code.cost ≤ time)
    (ideal_bound : (((EntropyVector.seedProgram W).law.map
      (fun words => failure (algorithm words))) true).toReal ≤ bound) :
    ((source.map (fun words => failure (algorithm words))) true).toReal ≤ bound + advantage :=
  transfer_algorithm source (EntropyVector.seedProgram W).law algorithm failure code
    implementation time advantage bound secure cost ideal_bound

end Stochastic.ComputationalSource
