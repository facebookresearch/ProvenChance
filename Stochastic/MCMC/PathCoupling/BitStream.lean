-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.MarkovStream
public import Stochastic.MCMC.CFTP.BitChoices
public import Stochastic.MCMC.PathCoupling.ChainLaw
@[expose] public section
namespace Stochastic.FiniteCoupling.BitStream
open MeasureTheory ProbabilityTheory

/-- The same cached exact categorical table used by the coupled runtime. -/
def weights {N : Nat} (plan : PathPlan N) (pair : Fin N × Fin N) : CategoricalDigits.Weights (N*N) :=
  CFTP.BitChoices.prepared (plan.coupling pair.1 pair.2).mass

/-- Divergence is retained as `none`; no default state is introduced. -/
noncomputable def output {N : Nat} (plan : PathPlan N) :
    Option (Fin N × Fin N) → (Nat → Bool) → Option (Fin N × Fin N)
  | none,_ => none
  | some pair,bits => (weights plan pair).outcome bits |>.map (pairEquiv N N).symm

noncomputable def suffix {N : Nat} (plan : PathPlan N) :
    Option (Fin N × Fin N) → (Nat → Bool) → (Nat → Bool)
  | none,bits => bits
  | some pair,bits => (weights plan pair).remainingStream bits

noncomputable def branches {N : Nat} (plan : PathPlan N) :
    Option (Fin N × Fin N) → PMF (Option (Fin N × Fin N))
  | none => PMF.pure none
  | some pair => (plan.coupling pair.1 pair.2).pmf.map some

theorem measurable_output {N : Nat} (plan : PathPlan N) (state : Option (Fin N × Fin N)) :
    Measurable (output plan state) := by
  cases state with
  | none => exact measurable_const
  | some pair =>
    exact (measurable_of_countable (Option.map (pairEquiv N N).symm)).comp
      (weights plan pair).measurable_outcome

theorem measurable_suffix {N : Nat} (plan : PathPlan N) (state : Option (Fin N × Fin N)) :
    Measurable (suffix plan state) := by
  cases state with
  | none => exact measurable_id
  | some pair => exact (weights plan pair).measurable_remainingStream

theorem suffix_law {N : Nat} (plan : PathPlan N) (state : Option (Fin N × Fin N)) :
    FairBitStream.measure.map (suffix plan state)=FairBitStream.measure := by
  cases state with
  | none => exact Measure.map_id
  | some pair => exact (weights plan pair).remaining_law_and_independence.1

theorem independent {N : Nat} (plan : PathPlan N) (state : Option (Fin N × Fin N)) :
    IndepFun (output plan state) (suffix plan state) FairBitStream.measure := by
  cases state with
  | none => exact indepFun_const_left none id
  | some pair =>
    exact (CFTP.BitChoices.outcome_remaining_independent (plan.coupling pair.1 pair.2).mass).comp
      (measurable_of_countable (Option.map (pairEquiv N N).symm)) measurable_id

theorem output_law {N : Nat} (plan : PathPlan N) (state : Option (Fin N × Fin N)) :
    FairBitStream.measure.map (output plan state)=(branches plan state).toMeasure := by
  cases state with
  | none =>
    change FairBitStream.measure.map (fun _ : Nat → Bool => (none : Option (Fin N × Fin N)))=(PMF.pure none).toMeasure
    simp only [Measure.map_const,measure_univ,one_smul,PMF.toMeasure_pure]
  | some pair =>
    change FairBitStream.measure.map (Option.map (pairEquiv N N).symm ∘ (weights plan pair).outcome)=_
    rw [← Measure.map_map (measurable_of_countable _) (weights plan pair).measurable_outcome]
    rw [weights,CFTP.BitChoices.prepared_outcome_law]
    rw [PMF.toMeasure_map (Option.map (pairEquiv N N).symm) _ (measurable_of_countable _)]
    apply congrArg PMF.toMeasure
    change ((plan.coupling pair.1 pair.2).mass.pmf.map some).map (Option.map (pairEquiv N N).symm)=
      ((plan.coupling pair.1 pair.2).mass.pmf.map (pairEquiv N N).symm).map some
    rw [PMF.map_comp,PMF.map_comp]
    rfl

/-- The finite laws of the adaptive optional-state interpreter coincide with
actual rational coupled-matrix powers. -/
theorem stateLaw {N : Nat} {left right : Speculative.Mass N} (plan : PathPlan N)
    (initial : Joint left right) (n : Nat) :
    AdaptiveMarkovStream.stateLaw (initial.pmf.map some) (branches plan) n=
      (iterateJoint plan initial n).pmf.map some := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AdaptiveMarkovStream.stateLaw,ih,PMF.bind_map,iterateJoint_pmf,PMF.map_bind]
    rfl

/-- Full finite-time laws of the written adaptive DDG interpreter, with
freshness propagated from the initial stream instead of assumed per step. -/
theorem trajectory_law {N : Nat} {left right : Speculative.Mass N} (plan : PathPlan N)
    (initial : Joint left right) (initialState : (Nat → Bool) → Option (Fin N × Fin N))
    (initialSource : (Nat → Bool) → (Nat → Bool))
    (stateMeasurable : Measurable initialState) (sourceMeasurable : Measurable initialSource)
    (sourceLaw : FairBitStream.measure.map initialSource=FairBitStream.measure)
    (stateIndependent : IndepFun initialState initialSource FairBitStream.measure)
    (initialLaw : FairBitStream.measure.map initialState=(initial.pmf.map some).toMeasure) (n : Nat) :
    FairBitStream.measure.map (fun bits =>
      (AdaptiveMarkovStream.trajectory initialState initialSource (output plan) (suffix plan) n bits).1)=
      ((iterateJoint plan initial n).pmf.map some).toMeasure := by
  rw [← stateLaw plan initial n]
  exact AdaptiveMarkovStream.trajectory_law FairBitStream.measure initialState initialSource
    (output plan) (suffix plan) stateMeasurable sourceMeasurable (measurable_output plan) (measurable_suffix plan)
    sourceLaw stateIndependent (suffix_law plan) (independent plan) (initial.pmf.map some) (branches plan)
    initialLaw (output_law plan) n

end Stochastic.FiniteCoupling.BitStream
