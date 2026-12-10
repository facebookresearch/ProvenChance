-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Pure
@[expose] public section
namespace SpeculativeDualTamperPositive
open Stochastic Stochastic.Speculative
open scoped BigOperators ENNReal

def mass : Mass 1 := Mass.pure 0

def plan : Plan 1 where
  pair := ⟨mass,mass⟩
  size_positive := by decide
  size_limit := by decide
  fuel := 0
  fuel_limit := by decide

def source : EntropyVector.Words (2*plan.words) := fun _ => 0

def outcome : Outcome 1 := ⟨0,0,true⟩

theorem result_const (words : EntropyVector.Words (2*plan.words)) :
    plan.runDualWords words=(some outcome,0) := by
  have hs : plan.pair.draft.sampler plan.fuel=BitProgram.pure (some (0 : Fin 1)) :=
    Mass.pure_sampler (0 : Fin 1) 0
  have supported : 0<plan.pair.draft.values[(0 : Fin 1).val] := by
    change 0<(Mass.pure (0 : Fin 1)).values[(0 : Fin 1).val]
    simp only [Mass.pure_value,ite_true]
    norm_num
  have hc := Pair.correction_equal plan.pair rfl (0 : Fin 1) supported plan.fuel
  unfold Plan.runDualWords Plan.runDualStages
  rw [hs]
  dsimp only [BitProgram.fromWords,BitProgram.run]
  rw [hc]
  rfl

theorem actual_output : plan.runDualWords source=(some outcome,0) := result_const source

theorem actual_query_cost : (plan.runDualWords source).2=0 := by
  rw [actual_output]

theorem actual_entropy_request : 2*plan.words*8=0 := rfl

theorem value_const (words : EntropyVector.Words (2*plan.words)) :
    (plan.runDualWords words).1=some outcome := by
  exact congrArg Prod.fst (result_const words)

theorem actual_value_law : (EntropyVector.seedProgram (2*plan.words)).law.map
    (fun words => (plan.runDualWords words).1)=PMF.pure (some outcome) := by
  have h : (fun words => (plan.runDualWords words).1)=
      Function.const (EntropyVector.Words (2*plan.words)) (some outcome) := funext value_const
  rw [h,PMF.map_const]

theorem actual_output_mass : ((EntropyVector.seedProgram (2*plan.words)).law.map
    (fun words => (plan.runDualWords words).1)) (some outcome)=1 := by
  rw [actual_value_law,PMF.pure_apply_self]

end SpeculativeDualTamperPositive
