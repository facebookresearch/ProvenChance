-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Data
public import Stochastic.MCMC.PathCoupling.Marginal
public import Stochastic.Sampling.BitWordRefinement
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped ENNReal

/-- A prepared shortest path constructs the exact endpoint coupling by gluing
its admitted sparse edge couplings. -/
def PathPlan.coupling {N : Nat} (plan : PathPlan N) (a b : Fin N) : Joint (plan.rows a) (plan.rows b) :=
  (plan.paths a b).coupling (localCouplings plan.edges)

theorem PathPlan.coupling_contract {N : Nat} (plan : PathPlan N) (a b : Fin N) :
    (plan.coupling a b).cost plan.metric.distance≤plan.rate*plan.metric.distance a b :=
  global_path_contraction (localCouplings plan.edges) plan.metric.self plan.metric.triangle
    plan.paths plan.shortest a b

def PathPlan.stepSampler {N : Nat} (plan : PathPlan N) (fuel : Nat) (a b : Fin N) :
    BitProgram (Option (Fin N × Fin N)) fuel := (plan.coupling a b).sampler fuel

def PathPlan.stepFromSource {N : Nat} (plan : PathPlan N) (fuel : Nat) (a b : Fin N)
    (reader : USize → IO ByteArray) (buffer : BitProgram.Buffer := {}) :
    IO ((Option (Fin N × Fin N) × Nat) × BitProgram.Buffer) :=
  BitProgram.executeFromSource (plan.stepSampler fuel a b) reader buffer

def PathPlan.stepFromWords {N : Nat} (plan : PathPlan N) (fuel : Nat) (a b : Fin N)
    (words : EntropyVector.Words ((fuel+63)/64)) : Option (Fin N × Fin N) × Nat :=
  BitProgram.fromWords (plan.stepSampler fuel a b) (by omega) words

/-- Failure to finish the finite DDG prefix is retained in the same pair law. -/
theorem PathPlan.step_approximation {N : Nat} (plan : PathPlan N) (fuel : Nat) (a b : Fin N) :
    LawApproximation (BitProgram.program (plan.stepSampler fuel a b)).law
      ((plan.coupling a b).pmf.map some) 1 (ENNReal.ofReal (((N*N-1 : Nat) : ℝ)/2^fuel)) :=
  (plan.coupling a b).sampler_approximation fuel

/-- The first output has the actual checked transition row law, with the
same explicit finite DDG defect as the pair sampler. -/
theorem PathPlan.step_first_approximation {N : Nat} (plan : PathPlan N) (fuel : Nat) (a b : Fin N) :
    LawApproximation (BitProgram.program ((plan.stepSampler fuel a b).map (Option.map Prod.fst))).law
      ((plan.rows a).pmf.map some) 1 (ENNReal.ofReal (((N*N-1 : Nat) : ℝ)/2^fuel)) := by
  have h := (plan.step_approximation fuel a b).map (Option.map Prod.fst)
  have he : ((plan.coupling a b).pmf.map some).map (Option.map Prod.fst)=((plan.rows a).pmf.map some) := by
    calc
      _ = ((plan.coupling a b).pmf.map Prod.fst).map some := by
        rw [PMF.map_comp,PMF.map_comp]
        rfl
      _ = _ := congrArg (fun p : PMF (Fin N) => p.map some) (plan.coupling a b).pmf_first
  rw [he] at h
  rw [BitProgram.program_map_law]
  exact h

theorem PathPlan.step_second_approximation {N : Nat} (plan : PathPlan N) (fuel : Nat) (a b : Fin N) :
    LawApproximation (BitProgram.program ((plan.stepSampler fuel a b).map (Option.map Prod.snd))).law
      ((plan.rows b).pmf.map some) 1 (ENNReal.ofReal (((N*N-1 : Nat) : ℝ)/2^fuel)) := by
  have h := (plan.step_approximation fuel a b).map (Option.map Prod.snd)
  have he : ((plan.coupling a b).pmf.map some).map (Option.map Prod.snd)=((plan.rows b).pmf.map some) := by
    calc
      _ = ((plan.coupling a b).pmf.map Prod.snd).map some := by
        rw [PMF.map_comp,PMF.map_comp]
        rfl
      _ = _ := congrArg (fun p : PMF (Fin N) => p.map some) (plan.coupling a b).pmf_second
  rw [he] at h
  rw [BitProgram.program_map_law]
  exact h

end Stochastic.FiniteCoupling
