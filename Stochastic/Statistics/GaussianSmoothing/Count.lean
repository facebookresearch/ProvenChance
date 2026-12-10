-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Pipeline
@[expose] public section

namespace Stochastic.GaussianSmoothing
open MeasureTheory ProbabilityTheory ContinuousSampling
open scoped ENNReal

/-- Failure counting lives in the same sampler syntax as coordinate draws. -/
def countAlgorithm : (trials : Nat) → Algorithm Bool → Algorithm (Fin (trials+1))
  | 0,_ => .pure 0
  | trials+1,trial => trial.bind (fun bit => (countAlgorithm trials trial).map
      (fun count => if bit then count.succ else count.castSucc))

theorem compile_count (trials : Nat) (trial : Algorithm Bool) :
    Algorithm.compile (countAlgorithm trials trial)=BinomialTrials.program trials (Algorithm.compile trial) := by
  induction trials with
  | zero => rfl
  | succ trials ih =>
      simp only [countAlgorithm,Algorithm.compile_bind,Algorithm.compile_map,BinomialTrials.program,ih]

theorem count_budget {trial : Algorithm Bool} {draws : Nat} (h : Algorithm.Budget trial draws) (trials : Nat) :
    Algorithm.Budget (countAlgorithm trials trial) (trials*draws) := by
  induction trials with
  | zero => simpa only [countAlgorithm,Nat.zero_mul] using Algorithm.Budget.pure (0 : Fin 1) 0
  | succ trials ih =>
      have result := Algorithm.budget_bind h (fun bit => Algorithm.budget_map ih
        (fun count => if bit then count.succ else count.castSucc))
      simpa only [countAlgorithm,Nat.add_mul,Nat.one_mul,Nat.add_comm] using result

def trialAlgorithm {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) : Algorithm Bool :=
  (GaussianVector.algorithm n (parameters center sigma)).map (fun values => decide (classifier values≠label))

theorem trial_budget {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) :
    Algorithm.Budget (trialAlgorithm center sigma classifier label) n :=
  Algorithm.budget_map (GaussianVector.budget n (parameters center sigma)) _

theorem trial_law {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) :
    (Algorithm.compile (trialAlgorithm center sigma classifier label)).law=
      (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label)).law := by
  rw [trialAlgorithm,Algorithm.compile_map,Program.law_map,failure_law,nativeClassLaw,PMF.map_comp]
  rfl

def runCountWords (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (words : EntropyVector.Words ((trials*n)*4)) : Fin (trials+1) :=
  Algorithm.replay (countAlgorithm trials (trialAlgorithm center sigma classifier label)) (trials*n)
    (count_budget (trial_budget center sigma classifier label) trials) (SeededTrials.blockEquiv (trials*n) 4 words)

theorem binomial_law_congr (trials : Nat) (p q : Program Bool) (law_equal : p.law=q.law) :
    (BinomialTrials.program trials p).law=(BinomialTrials.program trials q).law := by
  induction trials with
  | zero => rfl
  | succ trials ih =>
      simp only [BinomialTrials.program,Program.law_bind,Program.law_map]
      rw [law_equal]
      congr 1
      funext bit
      rw [ih]

/-- The entire native replay's binomial law is derived from its real compiler
and source codec. The source does not provide an independent-trials premise. -/
theorem runCountWords_law (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) :
    (EntropyVector.seedProgram ((trials*n)*4)).law.map (runCountWords trials center sigma classifier label)=
      (BinomialTrials.program trials (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label))).law := by
  have h := congrArg (fun p : PMF (Algorithm.Chunks (trials*n)) =>
    p.map (Algorithm.replay (countAlgorithm trials (trialAlgorithm center sigma classifier label)) (trials*n)
      (count_budget (trial_budget center sigma classifier label) trials))) (SeededTrials.block_law (trials*n) 4)
  rw [Algorithm.replay_law,compile_count] at h
  rw [PMF.map_comp] at h
  have function : Algorithm.replay (countAlgorithm trials (trialAlgorithm center sigma classifier label)) (trials*n)
      (count_budget (trial_budget center sigma classifier label) trials) ∘ SeededTrials.blockEquiv (trials*n) 4=
        runCountWords trials center sigma classifier label := rfl
  rw [function] at h
  have laws := trial_law center sigma classifier label
  have counts := binomial_law_congr trials _ _ laws
  exact h.trans counts

def countFromSource (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) (readBytes : USize → IO ByteArray) : IO (Fin (trials+1)) :=
  Algorithm.runFromSource (countAlgorithm trials (trialAlgorithm center sigma classifier label)) readBytes

end Stochastic.GaussianSmoothing
