-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.FreshOracle.TraceMass
@[expose] public section
namespace Stochastic.OracleProgram
open scoped BigOperators ENNReal

/-- Structural freshness makes the distinct-query footprint exactly the
number of retained replies, on every adaptive branch. -/
theorem fresh_footprint_card {ι β α : Type} [DecidableEq ι]
    (program : OracleProgram ι β α) (seen : Finset ι)
    (fresh : program.FreshOn seen) (oracle : ι → β) :
    (footprint (program.trace oracle)).card=(program.trace oracle).1.length := by
  induction program generalizing seen with
  | pure value => simp only [trace,footprint,List.map_nil,List.toFinset_nil,Finset.card_empty,List.length_nil]
  | query point next ih =>
    obtain ⟨_,branches⟩ := fresh
    have tailFresh := (fresh_trace_keys (next (oracle point)) (insert point seen)
      (branches (oracle point)) oracle).2
    have absent : point∉footprint ((next (oracle point)).trace oracle) := by
      intro member
      have inList : point∈(((next (oracle point)).trace oracle).1.map Prod.fst) :=
        List.mem_toFinset.mp member
      exact tailFresh point inList (Finset.mem_insert_self _ _)
    simp only [trace,footprint,List.map_cons,List.toFinset_cons,List.length_cons]
    change (insert point (footprint ((next (oracle point)).trace oracle))).card=
      ((next (oracle point)).trace oracle).1.length+1
    rw [Finset.card_insert_of_notMem absent]
    exact congrArg (fun n => n+1) (ih (oracle point) (insert point seen) (branches (oracle point)))

/-- Each uniform fresh reply contributes precisely one factor to a complete
trace, independently of the adaptive choice of its query key. -/
theorem fresh_uniform_trace_mass {ι α : Type} {B : Nat} (hB : 0<B)
    (program : OracleProgram ι (Fin B) α) (oracle : ι → Fin B) :
    freshTraceLaw (uniformLaw B hB) program (program.trace oracle)=
      ((B : ENNReal)⁻¹)^((program.trace oracle).1.length) := by
  rw [freshTraceLaw_trace_mass]
  simp only [uniformLaw_apply]
  rw [List.prod_eq_pow_length _ ((B : ENNReal)⁻¹) (by intro value member;exact (List.mem_map.mp member).choose_spec.2.symm)]
  simp only [List.length_map]

end Stochastic.OracleProgram
