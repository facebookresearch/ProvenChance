-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.FreshOracle.Trace
@[expose] public section
namespace Stochastic.OracleProgram

/-- Every supported independently generated fresh trace extends any old
oracle assignment on the already visited keys. No default reply is needed. -/
theorem freshTraceLaw_realizable {ι β α : Type} [DecidableEq ι] (replyLaw : PMF β)
    (program : OracleProgram ι β α) (seen : Finset ι) (fresh : program.FreshOn seen)
    (reference : ι → β) (result : List (ι × β) × α)
    (supported : result∈(freshTraceLaw replyLaw program).support) :
    ∃ oracle : ι → β, program.trace oracle=result ∧ ∀ point∈seen, oracle point=reference point := by
  classical
  induction program generalizing seen reference result with
  | pure value =>
    have equality : result=([],value) := PMF.mem_support_pure_iff _ _ |>.mp supported
    exact ⟨reference,equality.symm,fun _ _ => rfl⟩
  | query point next ih =>
    obtain ⟨different,branches⟩ := fresh
    change result∈(replyLaw.bind (fun reply => (freshTraceLaw replyLaw (next reply)).map
      (fun tail => ((point,reply)::tail.1,tail.2)))).support at supported
    obtain ⟨reply,_,hsupport⟩ := (PMF.mem_support_bind_iff replyLaw (fun reply => (freshTraceLaw replyLaw (next reply)).map
      (fun tail => ((point,reply)::tail.1,tail.2))) result).mp supported
    obtain ⟨tail,tailSupport,tailEq⟩ := (PMF.mem_support_map_iff (fun tail : List (ι × β) × α => ((point,reply)::tail.1,tail.2))
      (freshTraceLaw replyLaw (next reply)) result).mp hsupport
    obtain ⟨oracle,traceEq,agrees⟩ := ih reply (insert point seen) (branches reply)
      (Function.update reference point reply) tail tailSupport
    have atPoint : oracle point=reply := by
      rw [agrees point (Finset.mem_insert_self _ _),Function.update_self]
    refine ⟨oracle,?_,?_⟩
    · rw [trace,atPoint,traceEq]
      exact tailEq
    · intro old member
      have distinct : old≠point := by intro equal;subst old;exact different member
      rw [agrees old (Finset.mem_insert_of_mem member),Function.update_of_ne distinct]

end Stochastic.OracleProgram
