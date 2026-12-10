-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.RegenerationLaw
@[expose] public section
namespace Stochastic.AdaptiveMarkovStream
open MeasureTheory ProbabilityTheory
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

def trajectory (initial : Ω → S) (initialSource : Ω → Ω) (output : S → Ω → S) (suffix : S → Ω → Ω) :
    Nat → Ω → S × Ω
  | 0,ω => (initial ω,initialSource ω)
  | n+1,ω =>
    let previous := trajectory initial initialSource output suffix n ω
    (output previous.1 previous.2,suffix previous.1 previous.2)

noncomputable def stateLaw (initial : PMF S) (branches : S → PMF S) : Nat → PMF S
  | 0 => initial
  | n+1 => (stateLaw initial branches n).bind branches

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (initial : Ω → S) (initialSource : Ω → Ω)
    (output : S → Ω → S) (suffix : S → Ω → Ω)
    (initialMeasurable : Measurable initial) (sourceMeasurable : Measurable initialSource)
    (outputMeasurable : ∀ s, Measurable (output s)) (suffixMeasurable : ∀ s, Measurable (suffix s))

include initialMeasurable sourceMeasurable outputMeasurable suffixMeasurable

theorem measurable_trajectory (n : Nat) : Measurable (trajectory initial initialSource output suffix n) := by
  induction n with
  | zero => exact initialMeasurable.prodMk sourceMeasurable
  | succ n ih =>
    let previous := trajectory initial initialSource output suffix n
    have state := measurable_fst.comp ih
    have source := measurable_snd.comp ih
    exact (AdaptiveRegeneration.measurable_select (fun ω => (previous ω).1)
      (fun s ω => output s (previous ω).2) state (fun s => (outputMeasurable s).comp source)).prodMk
      (AdaptiveRegeneration.measurable_select (fun ω => (previous ω).1)
        (fun s ω => suffix s (previous ω).2) state (fun s => (suffixMeasurable s).comp source))

/-- Every adaptive step leaves a fresh stream independent of the retained
state, which may include an entire finite trajectory and reward accumulator. -/
theorem regenerative (initialLaw : μ.map initialSource=μ) (initialIndependent : IndepFun initial initialSource μ)
    (branchLaw : ∀ s, μ.map (suffix s)=μ) (branchIndependent : ∀ s, IndepFun (output s) (suffix s) μ) (n : Nat) :
    μ.map (fun ω => (trajectory initial initialSource output suffix n ω).2)=μ ∧
      IndepFun (fun ω => (trajectory initial initialSource output suffix n ω).1)
        (fun ω => (trajectory initial initialSource output suffix n ω).2) μ := by
  induction n with
  | zero => exact ⟨initialLaw,initialIndependent⟩
  | succ n ih =>
    let previous := trajectory initial initialSource output suffix n
    have measurablePrevious := measurable_trajectory initial initialSource output suffix
      initialMeasurable sourceMeasurable outputMeasurable suffixMeasurable n
    have h := AdaptiveRegeneration.law_and_independence μ (fun ω => (previous ω).1) (fun ω => (previous ω).2)
      output suffix (measurable_fst.comp measurablePrevious) (measurable_snd.comp measurablePrevious)
      ih.1 ih.2 outputMeasurable suffixMeasurable branchLaw branchIndependent
    exact ⟨h.1,h.2.comp measurable_snd measurable_id⟩

/-- The law of the written adaptive stream interpreter is the repeated bind
of its exact branch PMFs. The source-law premises are propagated above. -/
theorem trajectory_law (initialLaw : μ.map initialSource=μ) (initialIndependent : IndepFun initial initialSource μ)
    (suffixLaw : ∀ s, μ.map (suffix s)=μ) (branchIndependent : ∀ s, IndepFun (output s) (suffix s) μ)
    (prior : PMF S) (branches : S → PMF S) (priorLaw : μ.map initial=prior.toMeasure)
    (outputLaw : ∀ s, μ.map (output s)=(branches s).toMeasure) (n : Nat) :
    μ.map (fun ω => (trajectory initial initialSource output suffix n ω).1)=(stateLaw prior branches n).toMeasure := by
  induction n with
  | zero => exact priorLaw
  | succ n ih =>
    let previous := trajectory initial initialSource output suffix n
    have measurablePrevious := measurable_trajectory initial initialSource output suffix
      initialMeasurable sourceMeasurable outputMeasurable suffixMeasurable n
    have fresh := regenerative μ initial initialSource output suffix initialMeasurable sourceMeasurable
      outputMeasurable suffixMeasurable initialLaw initialIndependent suffixLaw branchIndependent n
    have joint := AdaptiveRegeneration.result_law μ (fun ω => (previous ω).1) (fun ω => (previous ω).2) output
      (measurable_fst.comp measurablePrevious) (measurable_snd.comp measurablePrevious) fresh.1 fresh.2
      outputMeasurable (stateLaw prior branches n) branches ih outputLaw
    have measurableResult : Measurable (AdaptiveRegeneration.result (fun ω => (previous ω).1)
        (fun ω => (previous ω).2) output) :=
      (measurable_fst.comp measurablePrevious).prodMk
        (AdaptiveRegeneration.measurable_select (fun ω => (previous ω).1) (fun s ω => output s (previous ω).2)
          (measurable_fst.comp measurablePrevious) (fun s => (outputMeasurable s).comp (measurable_snd.comp measurablePrevious)))
    have h := congrArg (fun measure : Measure (S × S) => measure.map Prod.snd) joint
    rw [Measure.map_map measurable_snd measurableResult,PMF.toMeasure_map Prod.snd _ measurable_snd] at h
    have projected : ((stateLaw prior branches n).bind (fun s => (branches s).map (fun value => (s,value)))).map Prod.snd=
        (stateLaw prior branches n).bind branches := by
      rw [PMF.map_bind]
      apply congrArg (stateLaw prior branches n).bind
      funext s
      rw [PMF.map_comp]
      exact PMF.map_id _
    rw [projected] at h
    exact h

end Stochastic.AdaptiveMarkovStream
