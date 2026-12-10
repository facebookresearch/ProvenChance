-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.GaussianExecution

@[expose] public section

namespace Stochastic.Optimization.GaussianExecution

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def noiseVariance (scale : ℝ) : ℝ≥0 := ⟨scale^2, sq_nonneg scale⟩

def observed (n : Nat) (path : Nat → ℝ) : ℝ × ℝ := (path 0,path n)

@[fun_prop] theorem observed_measurable (n : Nat) : Measurable (observed n) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply n)

def observedHistory (n : Nat) (h : History ℝ n) : ℝ × ℝ :=
  (GaussianOptimization.first n h,current n h)

@[fun_prop] theorem observedHistory_measurable (n : Nat) : Measurable (observedHistory n) :=
  (measurable_pi_apply (X := fun _ : Finset.Iic n => ℝ) ⟨0, by simp⟩).prodMk
    (measurable_pi_apply (X := fun _ : Finset.Iic n => ℝ) ⟨n, by simp⟩)

theorem idealNext_pair_kernel (η : ℝ) (hη : 0 ≤ η) (scale : ℝ) (n : Nat) (h : History ℝ n) :
    (((GaussianOptimization.model (noiseVariance scale)).stateStep
      (GaussianOptimization.historyRate η hη) n).kernel h).map
        (fun x => (GaussianOptimization.first n h,x)) =
      (idealNext η scale n (observedHistory n h)).measure := by
  rw [GradientKernel.stateStep_apply, Measure.map_map (by fun_prop) (by fun_prop)]
  change (gaussianReal (Nonconvex.gradient (current n h)) ⟨scale^2, sq_nonneg scale⟩).map _ =
    (gaussianReal 0 1).map _
  rw [← GaussianFloat.affine_law, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Observing the actual first and current trajectory states obeys exactly
the finite sampler's transition recurrence. This follows from the genuine
Ionescu–Tulcea joint law rather than assuming fresh conditional draws. -/
theorem observed_step (η : ℝ) (hη : 0 ≤ η) (scale : ℝ) (initial : Probability ℝ) (n : Nat) :
    let t := (GaussianOptimization.model (noiseVariance scale)).trajectory
      (GaussianOptimization.historyRate η hη) initial
    t.law.map (observed (n+1)) =
      (t.law.map (observed n)).bind (fun state => (idealNext η scale n state).measure) := by
  dsimp only
  let t := (GaussianOptimization.model (noiseVariance scale)).trajectory
    (GaussianOptimization.historyRate η hη) initial
  let μh := t.law.map (Trajectory.take n)
  let f : History ℝ n × ℝ → ℝ × ℝ := fun hx => (GaussianOptimization.first n hx.1,hx.2)
  have hf : Measurable f :=
    ((measurable_pi_apply (X := fun _ : Finset.Iic n => ℝ) ⟨0, by simp⟩).comp measurable_fst).prodMk
      measurable_snd
  have hj := congrArg (fun μ : Measure (History ℝ n × ℝ) => μ.map f) (t.step_joint_law n)
  rw [Measure.map_map hf ((Trajectory.measurable_prefix n).prodMk
    (measurable_pi_apply (X := fun _ : Nat => ℝ) (n+1)))] at hj
  change (μh ⊗ₘ (t.step n).kernel).map f = t.law.map (observed (n+1)) at hj
  have hp : t.law.map (observed n) = μh.map (observedHistory n) := by
    dsimp only [μh]
    rw [Measure.map_map (observedHistory_measurable n) (Trajectory.measurable_prefix n)]
    rfl
  rw [← hj, hp, Measure.bind_map (observedHistory_measurable n).aemeasurable
    (idealNext_measurable η scale n).aemeasurable]
  ext s hs
  rw [Measure.map_apply hf hs, Measure.compProd_apply (hs.preimage hf),
    Measure.bind_apply (f := fun h : History ℝ n => (idealNext η scale n (observedHistory n h)).measure)
      hs ((idealNext_measurable η scale n).comp (observedHistory_measurable n)).aemeasurable]
  apply lintegral_congr
  intro h
  change ((t.step n).kernel h) ((fun x => (GaussianOptimization.first n h,x)) ⁻¹' s) = _
  rw [← Measure.map_apply (f := fun x : ℝ => (GaussianOptimization.first n h,x))
    (by fun_prop) hs]
  exact congrArg (fun μ : Measure (ℝ × ℝ) => μ s) (idealNext_pair_kernel η hη scale n h)

theorem observed_initial (η : ℝ) (hη : 0 ≤ η) (scale u : ℝ) :
    (((GaussianOptimization.model (noiseVariance scale)).trajectory
      (GaussianOptimization.historyRate η hη) (Probability.pure u)).law).map (observed 0) =
        (Probability.pure (u,u)).measure := by
  rw [show observed 0 = (fun x : ℝ => (x,x)) ∘ (fun path : Nat → ℝ => path 0) from rfl,
    ← Measure.map_map (g := fun x : ℝ => (x,x)) (f := fun path : Nat → ℝ => path 0)
      (by fun_prop) (measurable_pi_apply (X := fun _ : Nat => ℝ) 0),
    Trajectory.initial_law]
  change (Measure.dirac u).map (fun x : ℝ => (x,x)) = Measure.dirac (u,u)
  exact Measure.map_dirac' (by fun_prop) u

/-- Every finite-horizon sampler model is the first/current marginal of the
same continuous trajectory used in the regret and convergence theorems. -/
theorem iterateLaw_trajectory (η : ℝ) (hη : 0 ≤ η) (scale u : ℝ) (n : Nat) :
    (Sampler.iterateLaw (idealNext η scale) (idealNext_measurable η scale)
      (Probability.pure (u,u)) n).measure =
        (((GaussianOptimization.model (noiseVariance scale)).trajectory
          (GaussianOptimization.historyRate η hη) (Probability.pure u)).law).map (observed n) := by
  induction n with
  | zero => exact (observed_initial η hη scale u).symm
  | succ n ih =>
    simp only [Sampler.iterateLaw, Probability.bind_measure]
    rw [ih]
    exact (observed_step η hη scale (Probability.pure u) n).symm

end Stochastic.Optimization.GaussianExecution
