-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.Categorical
public import Stochastic.MCMC.Unbiased.RewardBounds
@[expose] public section
namespace Stochastic.FiniteCoupling.Initialization
open MeasureTheory ProbabilityTheory
open scoped BigOperators

instance historyMeasurableSpace (N : Nat) : MeasurableSpace (List (Fin N)) := ⊤

/-- Three draws build the actual lag-one initialization in reverse history
order: X0, Y0, then X1 from the stored row at X0. -/
def mass {N : Nat} (plan : UnbiasedPlan N) : List (Fin N) → Speculative.Mass N
  | [_,x0] => plan.stationary.chain.rows x0
  | _ => plan.initial

def update {N : Nat} (history : List (Fin N)) (choice : Fin N) : List (Fin N) := choice::history

noncomputable def trajectory {N : Nat} (plan : UnbiasedPlan N) :
    Nat → (Nat → Bool) → Option (List (Fin N)) × (Nat → Bool) :=
  AdaptiveMarkovStream.trajectory (fun _ => some []) id
    (AdaptiveCategorical.output (mass plan) update) (AdaptiveCategorical.suffix (mass plan))

noncomputable def historyLaw {N : Nat} (plan : UnbiasedPlan N) : PMF (Option (List (Fin N))) :=
  plan.initial.pmf.bind (fun x0 => plan.initial.pmf.bind (fun y0 =>
    (plan.stationary.chain.rows x0).pmf.map (fun x1 => some [x1,y0,x0])))

theorem stateLaw_three {N : Nat} (plan : UnbiasedPlan N) :
    AdaptiveMarkovStream.stateLaw (PMF.pure (some []))
      (AdaptiveCategorical.branches (mass plan) update) 3=historyLaw plan := by
  simp only [AdaptiveMarkovStream.stateLaw,PMF.pure_bind,AdaptiveCategorical.branches,
    PMF.bind_map,PMF.bind_bind,PMF.map_comp,mass,update,Function.comp_def]
  rfl

theorem history_law {N : Nat} (plan : UnbiasedPlan N) :
    FairBitStream.measure.map (fun bits => (trajectory plan 3 bits).1)=(historyLaw plan).toMeasure := by
  have h := AdaptiveCategorical.trajectory_law (mass plan) update [] 3
  rw [stateLaw_three] at h
  exact h

theorem measurable_trajectory {N : Nat} (plan : UnbiasedPlan N) (n : Nat) : Measurable (trajectory plan n) :=
  AdaptiveMarkovStream.measurable_trajectory (fun _ => some []) id
    (AdaptiveCategorical.output (mass plan) update) (AdaptiveCategorical.suffix (mass plan))
    measurable_const measurable_id (AdaptiveCategorical.measurable_output (mass plan) update)
    (AdaptiveCategorical.measurable_suffix (mass plan)) n

/-- The retained suffix after all three state-dependent initial draws is
fresh and independent of their complete retained history. -/
theorem fresh {N : Nat} (plan : UnbiasedPlan N) :
    FairBitStream.measure.map (fun bits => (trajectory plan 3 bits).2)=FairBitStream.measure ∧
      IndepFun (fun bits => (trajectory plan 3 bits).1) (fun bits => (trajectory plan 3 bits).2) FairBitStream.measure :=
  AdaptiveMarkovStream.regenerative FairBitStream.measure (fun _ => some []) id
    (AdaptiveCategorical.output (mass plan) update) (AdaptiveCategorical.suffix (mass plan))
    measurable_const measurable_id (AdaptiveCategorical.measurable_output (mass plan) update)
    (AdaptiveCategorical.measurable_suffix (mass plan)) Measure.map_id (indepFun_const_left (some []) id)
    (AdaptiveCategorical.suffix_law (mass plan)) (AdaptiveCategorical.independent (mass plan) update) 3

def pair {N : Nat} : Option (List (Fin N)) → Option (Fin N × Fin N)
  | some [x1,y0,_] => some (x1,y0)
  | _ => none

def first {N : Nat} : Option (List (Fin N)) → Option (Fin N)
  | some [_,_,x0] => some x0
  | _ => none

/-- Product starting laws are represented by the same stored exact joint
matrix used by the lagged-chain analysis. -/
theorem productJoint_pmf {N : Nat} (left right : Speculative.Mass N) :
    (productJoint left right).pmf=left.pmf.bind (fun a => right.pmf.map (fun b => (a,b))) := by
  apply PMF.ext
  rintro ⟨a0,b0⟩
  rw [Joint.pmf_apply,PMF.bind_apply]
  simp only [PMF.map_apply,Prod.mk.injEq]
  change ENNReal.ofReal (((productJoint left right).weight a0 b0 : ℚ) : ℝ)=
    ∑' a, left.pmf a*(∑' b, if a0=a ∧ b0=b then right.pmf b else 0)
  have inner : ∀ a : Fin N, (∑' b : Fin N, if a0=a ∧ b0=b then right.pmf b else 0)=
      if a0=a then right.pmf b0 else 0 := by
    intro a
    by_cases h : a0=a
    · simp only [h,true_and,ite_true,tsum_ite_eq']
    · simp only [h,false_and,ite_false,tsum_zero]
  simp_rw [inner,mul_ite,mul_zero]
  rw [tsum_ite_eq',Speculative.Mass.pmf_apply,Speculative.Mass.pmf_apply]
  change ENNReal.ofReal ((left.values[a0.val]*right.values[b0.val] : ℚ) : ℝ)=_
  rw [Rat.cast_mul,ENNReal.ofReal_mul (by exact_mod_cast left.nonnegative a0)]

theorem pair_pmf {N : Nat} (plan : UnbiasedPlan N) :
    (historyLaw plan).map pair=
      ((productJoint (push plan.initial plan.stationary.chain.rows) plan.initial).pmf.map some) := by
  unfold historyLaw
  rw [PMF.map_bind]
  simp_rw [PMF.map_bind,PMF.map_comp]
  change plan.initial.pmf.bind (fun x0 => plan.initial.pmf.bind (fun y0 =>
      (plan.stationary.chain.rows x0).pmf.map (fun x1 => some (x1,y0))))=_
  rw [productJoint_pmf,push_pmf,PMF.map_bind]
  simp_rw [PMF.bind_bind,PMF.map_comp]
  apply congrArg plan.initial.pmf.bind
  funext x0
  change plan.initial.pmf.bind (fun y0 => (plan.stationary.chain.rows x0).pmf.bind
      (fun x1 => PMF.pure (some (x1,y0))))=
    (plan.stationary.chain.rows x0).pmf.bind (fun x1 => plan.initial.pmf.bind
      (fun y0 => PMF.pure (some (x1,y0))))
  exact PMF.bind_comm _ _ _

/-- The initial X0 still has the declared initial law, even though X1 was
sampled adaptively from its transition row. -/
theorem first_pmf {N : Nat} (plan : UnbiasedPlan N) :
    (historyLaw plan).map first=plan.initial.pmf.map some := by
  unfold historyLaw
  rw [PMF.map_bind]
  simp_rw [PMF.map_bind,PMF.map_comp]
  change plan.initial.pmf.bind (fun x0 => plan.initial.pmf.bind (fun _ =>
    (plan.stationary.chain.rows x0).pmf.map (fun _ => some x0)))=_
  simp only [PMF.map,Function.comp_def,PMF.bind_const]

end Stochastic.FiniteCoupling.Initialization
