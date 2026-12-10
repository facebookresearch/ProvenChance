-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Transition
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

@[expose] public section

namespace Stochastic

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

/-- A trajectory may choose the next law from its entire finite history. -/
structure Trajectory (State : Type u) [MeasurableSpace State] where
  initial : Probability State
  step : (n : Nat) → Transition ((Finset.Iic n) → State) State

namespace Trajectory

variable {State : Type u} [MeasurableSpace State]

noncomputable def law (t : Trajectory State) : Measure (Nat → State) :=
  Kernel.trajMeasure t.initial.measure (fun n => (t.step n).kernel)

instance (t : Trajectory State) : IsProbabilityMeasure t.law := by
  unfold law
  infer_instance

def take (n : Nat) : (Nat → State) → ((Finset.Iic n) → State) := Preorder.frestrictLe n

@[fun_prop] theorem measurable_prefix (n : Nat) : Measurable (take (State := State) n) :=
  Preorder.measurable_frestrictLe n

/-- Finite history marginals are consistent under restriction. -/
theorem prefix_consistent (t : Trajectory State) (a b : Nat) (hab : a ≤ b) :
    (t.law.map (take b)).map (Preorder.frestrictLe₂ (π := fun _ : Nat => State) hab) =
      t.law.map (take a) := by
  rw [Measure.map_map (Preorder.measurable_frestrictLe₂ (X := fun _ : Nat => State) hab)
    (measurable_prefix b)]
  congr 1

/-- Extracting the next state together with its history gives the stated
transition kernel, including outcome-dependent transitions. -/
theorem step_joint_law (t : Trajectory State) (n : Nat) :
    t.law.map (take n) ⊗ₘ (t.step n).kernel =
      t.law.map (fun x => (take n x, x (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

theorem conditional_step [StandardBorelSpace State] [Nonempty State]
    (t : Trajectory State) (n : Nat) :
    condDistrib (fun x => x (n+1)) (take n) t.law =ᵐ[t.law.map (take n)]
      (t.step n).kernel := Kernel.condDistrib_trajMeasure

/-- State-dependent transitions are a special case of history-dependent ones. -/
noncomputable def markov (initial : Probability State) (step : Nat → Transition State State) :
    Trajectory State where
  initial := initial
  step n := (Transition.pure (fun history : (Finset.Iic n) → State => history ⟨n, by simp⟩)
    (measurable_pi_apply _)).compose (step n)

end Trajectory
end Stochastic
