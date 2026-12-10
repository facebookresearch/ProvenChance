-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.AdaptiveOracle
@[expose] public section
namespace Stochastic.OracleProgram
open scoped BigOperators ENNReal

/-- A query program is fresh only if every possible reply branch avoids all
previous keys. This condition is structural, before a source is executed. -/
def FreshOn {ι β α : Type} [DecidableEq ι] (seen : Finset ι) : OracleProgram ι β α → Prop
  | .pure _ => True
  | .query point next => point∉seen ∧ ∀ reply, FreshOn (insert point seen) (next reply)

/-- The ideal comparison redraws each reply independently while preserving
the same adaptive query program and complete retained trace. -/
noncomputable def freshTraceLaw {ι β α : Type} (replyLaw : PMF β) :
    OracleProgram ι β α → PMF (List (ι × β) × α)
  | .pure value => PMF.pure ([],value)
  | .query point next => replyLaw.bind (fun reply =>
      (freshTraceLaw replyLaw (next reply)).map (fun result => ((point,reply)::result.1,result.2)))

/-- Every returned deterministic trace contains its actual oracle replies. -/
theorem trace_reply {ι β α : Type} (program : OracleProgram ι β α) (oracle : ι → β)
    (point : ι) (reply : β) (member : (point,reply)∈(program.trace oracle).1) : oracle point=reply := by
  induction program with
  | pure value => cases member
  | query queried next ih =>
    simp only [trace,List.mem_cons,Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl⟩ | tail
    · rfl
    · exact ih (oracle queried) tail

/-- The structural certificate proves that all queried keys are distinct on
all executions and that no previously used key is visited. -/
theorem fresh_trace_keys {ι β α : Type} [DecidableEq ι] (program : OracleProgram ι β α)
    (seen : Finset ι) (fresh : program.FreshOn seen) (oracle : ι → β) :
    ((program.trace oracle).1.map Prod.fst).Nodup ∧
      ∀ point∈((program.trace oracle).1.map Prod.fst), point∉seen := by
  induction program generalizing seen with
  | pure value => simp only [trace,List.map_nil,List.nodup_nil,List.not_mem_nil,false_implies,implies_true,and_self]
  | query point next ih =>
    obtain ⟨different,branches⟩ := fresh
    obtain ⟨tailNodup,tailFresh⟩ := ih (oracle point) (insert point seen) (branches (oracle point))
    constructor
    · simp only [trace,List.map_cons,List.nodup_cons]
      refine ⟨?_,tailNodup⟩
      intro duplicate
      exact tailFresh point duplicate (Finset.mem_insert_self _ _)
    · intro visited member
      simp only [trace,List.map_cons,List.mem_cons] at member
      rcases member with rfl | tail
      · exact different
      · intro previous
        exact tailFresh visited tail (Finset.mem_insert_of_mem previous)

end Stochastic.OracleProgram
