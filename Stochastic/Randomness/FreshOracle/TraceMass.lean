-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.FreshOracle.Trace
@[expose] public section
namespace Stochastic.OracleProgram
open scoped BigOperators ENNReal

open scoped Classical in
/-- A retained query/reply head identifies its reply and remaining trace;
no injectivity assumption on the token kernel is needed. -/
theorem prepend_map_mass {ι β α : Type} (law : PMF (List (ι × β) × α)) (point : ι)
    (reply expected : β) (result : List (ι × β) × α) :
    (law.map (fun tail => ((point,reply)::tail.1,tail.2))) ((point,expected)::result.1,result.2)=
      if expected=reply then law result else 0 := by
  classical
  by_cases equal : expected=reply
  · subst reply
    rw [ite_eq_left rfl,PMF.map_apply]
    have fiber : ∀ tail : List (ι × β) × α,
        ((point,expected)::result.1,result.2)=((point,expected)::tail.1,tail.2) ↔ result=tail := by
      intro tail
      constructor
      · intro h
        have parts := Prod.mk.inj h
        exact Prod.ext (List.cons.inj parts.1).2 parts.2
      · intro h
        rw [h]
    simp_rw [fiber]
    exact tsum_ite_eq' result law
  · rw [ite_eq_right equal,PMF.map_apply]
    have different : ∀ tail : List (ι × β) × α,
        ((point,expected)::result.1,result.2)≠((point,reply)::tail.1,tail.2) := by
      intro tail equality
      have heads := (List.cons.inj (Prod.mk.inj equality).1).1
      exact equal (congrArg Prod.snd heads)
    simp only [ite_eq_right (different _),tsum_zero]

/-- Independent fresh replies assign a reachable complete trace exactly the
product of the probabilities of its retained replies. -/
theorem freshTraceLaw_trace_mass {ι β α : Type} (replyLaw : PMF β)
    (program : OracleProgram ι β α) (oracle : ι → β) :
    freshTraceLaw replyLaw program (program.trace oracle)=
      ((program.trace oracle).1.map (fun entry => replyLaw entry.2)).prod := by
  classical
  induction program with
  | pure value => simp only [freshTraceLaw,trace,PMF.pure_apply,ite_true,List.map_nil,List.prod_nil]
  | query point next ih =>
    rw [freshTraceLaw,trace,PMF.bind_apply]
    simp only [prepend_map_mass,mul_ite,mul_zero]
    rw [tsum_ite_eq']
    rw [ih (oracle point)]
    rfl

end Stochastic.OracleProgram
