-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.FiniteProduct
public import Stochastic.Sampling.Continuous.Certificate
public import Stochastic.Statistics.SeededTrials
public import Stochastic.Numeric.IEEEOracleMeasurable
@[expose] public section

namespace Stochastic.GaussianVector
open MeasureTheory ProbabilityTheory ContinuousSampling
open scoped BigOperators NNReal ENNReal

/-- Every coordinate samples a Gaussian with its own center before rounding.
No rounded standard-normal value is added to a stored Float center. -/
def algorithm : (n : Nat) → (Fin n → LocationScaleQuantile.Parameters) → Algorithm (Fin n → Float)
  | 0,_ => .pure Fin.elim0
  | n+1,parameters => .sample (.gaussian (parameters 0))
      (fun value => (algorithm n (fun i => parameters i.succ)).map (Fin.cons value))

theorem budget (n : Nat) : ∀ parameters, Algorithm.Budget (algorithm n parameters) n := by
  induction n with
  | zero => intro parameters; exact Algorithm.Budget.pure Fin.elim0 0
  | succ n ih =>
      intro parameters
      exact Algorithm.Budget.sample (.gaussian (parameters 0)) _ n
        (fun value => Algorithm.budget_map (ih (fun i : Fin n => parameters i.succ))
          (Fin.cons (α := fun _ : Fin (n+1) => Float) value))

private theorem ideal_map {α β : Type*} (program : Algorithm α) (f : α → β) :
    Algorithm.idealLaw (program.map f)=(Algorithm.idealLaw program).map f := by
  rw [Algorithm.map,Algorithm.idealLaw_bind]
  simp only [Algorithm.idealLaw]
  rfl

theorem ideal_law (n : Nat) : ∀ parameters,
    Algorithm.idealLaw (algorithm n parameters)=FiniteProduct.pmf
      (fun i => LocationScaleQuantile.roundedLaw .gaussian (parameters i)) := by
  induction n with
  | zero => intro parameters; rfl
  | succ n ih =>
      intro parameters
      simp only [algorithm,Algorithm.idealLaw,Distribution.idealLaw,FiniteProduct.pmf]
      congr 1
      funext value
      rw [ideal_map,ih]

noncomputable def measure {n : Nat} (parameters : Fin n → LocationScaleQuantile.Parameters) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => LocationScaleQuantile.measure .gaussian (parameters i))

noncomputable def round {n : Nat} (values : Fin n → ℝ) : Fin n → Float :=
  fun i => IEEEUniform.ieeeRounded .nearest (values i)

@[fun_prop] theorem measurable_round (n : Nat) : Measurable (@round n) := by
  unfold round
  fun_prop

/-- The entire ideal Float vector is the correctly rounded continuous
Gaussian vector with the actual coordinate centers and scales. -/
theorem ideal_toMeasure (n : Nat) (parameters : Fin n → LocationScaleQuantile.Parameters) :
    (Algorithm.idealLaw (algorithm n parameters)).toMeasure=(measure parameters).map round := by
  rw [ideal_law,FiniteProduct.toMeasure]
  have product_map : (measure parameters).map round=Measure.pi (fun i =>
      (LocationScaleQuantile.measure .gaussian (parameters i)).map
        (IEEEUniform.ieeeRounded .nearest)) :=
    Measure.pi_map_pi
      (μ := fun i => LocationScaleQuantile.measure .gaussian (parameters i))
      (f := fun _ (x : ℝ) => IEEEUniform.ieeeRounded .nearest x)
      (fun _ => (IEEEOracleMeasurable.measurable_ieeeRounded .nearest).aemeasurable)
  rw [product_map]
  congr 1
  funext i
  exact LocationScaleQuantile.roundedLaw_toMeasure .gaussian (parameters i)

/-- The sampler pays one all-event error per coordinate, independent of the
classifier's number of classes. Both directions include sampler completion. -/
theorem approximation (n : Nat) (parameters : Fin n → LocationScaleQuantile.Parameters) :
    LawApproximation (Algorithm.compile (algorithm n parameters)).law
      (Algorithm.idealLaw (algorithm n parameters)) 1 ((n : ENNReal)*ENNReal.ofReal (1/2^128)) ∧
    LawApproximation (Algorithm.idealLaw (algorithm n parameters))
      (Algorithm.compile (algorithm n parameters)).law 1 ((n : ENNReal)*ENNReal.ofReal (1/2^128)) :=
  Algorithm.budget_laws (budget n parameters)

def runWords (n : Nat) (parameters : Fin n → LocationScaleQuantile.Parameters)
    (source : EntropyVector.Words (n*4)) : Fin n → Float :=
  Algorithm.replay (algorithm n parameters) n (budget n parameters) (SeededTrials.blockEquiv n 4 source)

theorem runWords_law (n : Nat) (parameters : Fin n → LocationScaleQuantile.Parameters) :
    (EntropyVector.seedProgram (n*4)).law.map (runWords n parameters)=
      (Algorithm.compile (algorithm n parameters)).law := by
  have h := congrArg (fun p : PMF (Algorithm.Chunks n) =>
    p.map (Algorithm.replay (algorithm n parameters) n (budget n parameters))) (SeededTrials.block_law n 4)
  rw [Algorithm.replay_law] at h
  rw [PMF.map_comp] at h
  have function : Algorithm.replay (algorithm n parameters) n (budget n parameters) ∘
      SeededTrials.blockEquiv n 4=runWords n parameters := rfl
  rw [function] at h
  exact h

/-- Execute the same syntax. Every coordinate's exact 32-byte read is
validated by the existing codec and IO errors propagate. -/
def fromSource (n : Nat) (parameters : Fin n → LocationScaleQuantile.Parameters)
    (readBytes : USize → IO ByteArray) : IO (Fin n → Float) :=
  Algorithm.runFromSource (algorithm n parameters) readBytes

end Stochastic.GaussianVector
