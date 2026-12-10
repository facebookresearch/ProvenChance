-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.FreshOracle.Footprint
public import Stochastic.Randomness.FreshOracle.Realizability
@[expose] public section
namespace Stochastic.OracleProgram
open scoped BigOperators ENNReal

/-- Fixed distinct uniform tuple laws determine the entire fresh adaptive
execution. The query budget is structural and holds on every reply branch. -/
theorem fresh_trace_law_of_uniform_tuples {ι Ω α : Type} [DecidableEq ι]
    {B : Nat} (hB : 0<B) (program : OracleProgram ι (Fin B) α)
    (k : Nat) (budget : program.Within k) (fresh : program.FreshOn ∅)
    (source : PMF Ω) (key : Ω → ι → Fin B)
    (tuples : ∀ (t : Nat) (points : Fin t → ι), Function.Injective points → t ≤ k →
      source.map (fun seed i => key seed (points i))=(FinitePolynomial.seedProgram B hB t).law) :
    source.map (fun seed => program.trace (key seed))=freshTraceLaw (uniformLaw B hB) program := by
  classical
  ext result
  by_cases reachable : ∃ reference : ι → Fin B, program.trace reference=result
  · obtain ⟨reference,hresult⟩ := reachable
    let visited := footprint (program.trace reference)
    let enumeration : visited ≃ Fin visited.card := Fintype.equivFinOfCardEq (Fintype.card_coe visited)
    let points (i : Fin visited.card) : ι := (enumeration.symm i).val
    have distinct : Function.Injective points := Subtype.val_injective.comp enumeration.symm.injective
    have fiber (oracle : ι → Fin B) : program.trace oracle=result ↔
        (fun i => oracle (points i))=(fun i => reference (points i)) := by
      rw [← hresult,program.trace_eq_iff]
      constructor
      · intro agrees
        funext i
        exact agrees (points i) (enumeration.symm i).property
      · intro agrees point member
        let i := enumeration ⟨point,member⟩
        have atPoint : points i=point := congrArg Subtype.val (enumeration.symm_apply_apply ⟨point,member⟩)
        simpa only [atPoint] using congrFun agrees i
    let values : Fin visited.card → Fin B := fun i => reference (points i)
    let test (tuple : Fin visited.card → Fin B) : Bool := decide (tuple=values)
    have fixed := tuples visited.card points distinct (budget reference)
    have tested := congrArg (fun law : PMF (Fin visited.card → Fin B) => law.map test) fixed
    simp only [PMF.map_comp,Function.comp_def] at tested
    have uniformMass : ((FinitePolynomial.seedProgram B hB visited.card).law.map test) true=
        ((B : ENNReal)⁻¹)^visited.card := by
      have mass := map_mass_from_fiber (FinitePolynomial.seedProgram B hB visited.card).law
        id values (fun tuple => tuple=values) (fun _ => Iff.rfl)
      rw [PMF.map_id] at mass
      rw [← mass,FinitePolynomial.seed_mass]
    calc
      _=(source.map (fun seed => test (fun i => key seed (points i)))) true :=
        map_mass_from_fiber source _ result _ (fun seed => fiber (key seed))
      _=((FinitePolynomial.seedProgram B hB visited.card).law.map test) true :=
        congrArg (fun law : PMF Bool => law true) tested
      _=((B : ENNReal)⁻¹)^visited.card := uniformMass
      _=freshTraceLaw (uniformLaw B hB) program result := by
        rw [← hresult,fresh_uniform_trace_mass]
        exact congrArg (fun n => ((B : ENNReal)⁻¹)^n) (fresh_footprint_card program ∅ fresh reference)
  · have unreachable : ∀ seed, program.trace (key seed)≠result :=
      fun seed equal => reachable ⟨key seed,equal⟩
    rw [map_mass_unreachable source _ result unreachable]
    symm
    by_contra nonzero
    have supported : result∈(freshTraceLaw (uniformLaw B hB) program).support := nonzero
    obtain ⟨oracle,equal,_⟩ := freshTraceLaw_realizable (uniformLaw B hB) program ∅ fresh
      (fun _ => ⟨0,hB⟩) result supported
    exact reachable ⟨oracle,equal⟩

/-- The implemented binary polynomial source has the exact law of fresh
independent replies through its checked coefficient/query budget. -/
theorem binary_fresh_trace_law (n : Nat) (hn : n*2 ≤ BinaryGenerator.cardinal)
    {α : Type} (program : OracleProgram (Fin BinaryGenerator.cardinal) (Fin BinaryGenerator.cardinal) α)
    (budget : program.Within (n*2)) (fresh : program.FreshOn ∅) :
    (EntropyVector.seedProgram n).law.map (fun seed => program.trace (BinaryGenerator.seededIndex seed))=
      freshTraceLaw (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive) program := by
  apply fresh_trace_law_of_uniform_tuples BinaryGenerator.cardinal_positive program (n*2) budget fresh
  intro t points distinct limit
  exact BinaryGenerator.tuple_law points distinct limit hn

end Stochastic.OracleProgram
