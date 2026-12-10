-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.BinaryGenerator
@[expose] public section

/-! Adaptive oracle programs retain the complete query/reply trace. Fixed
limited-independence laws determine adaptive executions through their distinct
query budget; repeated reads reuse the original entry. The native binary-field
instantiation uses its proved whole-word seed law and carryless evaluation. -/

namespace Stochastic
universe u v w r s

/-- A terminating oracle program. Later queries can depend on earlier replies. -/
inductive OracleProgram (ι : Type u) (β : Type v) (α : Type w) where
  | pure (value : α)
  | query (point : ι) (next : β → OracleProgram ι β α)

namespace OracleProgram
variable {ι : Type u} {β : Type v} {α : Type w}

def trace : OracleProgram ι β α → (ι → β) → List (ι × β) × α
  | .pure value, _ => ([],value)
  | .query point next, oracle =>
      let result := trace (next (oracle point)) oracle
      ((point,oracle point)::result.1,result.2)

/-- Execute the same query program with a tail-recursive result interpreter. -/
def run : OracleProgram ι β α → (ι → β) → α
  | .pure value, _ => value
  | .query point next, oracle => run (next (oracle point)) oracle

theorem run_eq_trace_value (program : OracleProgram ι β α) (oracle : ι → β) :
    program.run oracle = (program.trace oracle).2 := by
  induction program with
  | pure value => rfl
  | query point next ih => exact ih (oracle point)

def footprint [DecidableEq ι] (result : List (ι × β) × α) : Finset ι :=
  (result.1.map Prod.fst).toFinset

/-- A complete trace is determined by precisely the oracle entries it visits.
Repeated queries reuse the same entry. -/
theorem trace_eq_iff [DecidableEq ι] (program : OracleProgram ι β α)
    (oracle reference : ι → β) :
    program.trace oracle = program.trace reference ↔
      ∀ point ∈ footprint (program.trace reference), oracle point = reference point := by
  induction program with
  | pure value => simp [trace,footprint]
  | query point next ih =>
      constructor
      · intro h
        have hpoint : oracle point = reference point := by
          have hh := congrArg (fun result : List (ι × β) × α => result.1.head?.map Prod.snd) h
          exact Option.some.inj (by simpa only [trace,List.head?_cons,Option.map_some] using hh)
        have htail : (next (reference point)).trace oracle = (next (reference point)).trace reference := by
          have hh : ((next (reference point)).trace oracle).1 = ((next (reference point)).trace reference).1 ∧
              ((next (reference point)).trace oracle).2 = ((next (reference point)).trace reference).2 := by
            simpa only [trace,hpoint,Prod.mk.injEq,List.cons.injEq,true_and] using h
          exact Prod.ext hh.1 hh.2
        intro j hj
        simp only [trace,footprint,List.map_cons,List.toFinset_cons,Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact hpoint
        · exact (ih (reference point)).mp htail j hj
      · intro h
        have hpoint : oracle point = reference point := h point (by simp [trace,footprint])
        have htail := (ih (reference point)).mpr (by
          intro j hj
          exact h j (by simpa only [trace,footprint,List.map_cons,List.toFinset_cons,Finset.mem_insert] using Or.inr hj))
        simp only [trace,hpoint,htail]

/-- A bound on distinct entries visited, independent of the total number of
repeated oracle calls. -/
def Within [DecidableEq ι] (k : Nat) (program : OracleProgram ι β α) : Prop :=
  ∀ oracle, (footprint (program.trace oracle)).card ≤ k

theorem map_mass_from_fiber {Ω : Type r} {γ : Type s} (law : PMF Ω) (f : Ω → γ) (value : γ)
    (event : Ω → Prop) [DecidablePred event] (fiber : ∀ x, f x = value ↔ event x) :
    (law.map f) value = (law.map (fun x => decide (event x))) true := by
  classical
  simp only [PMF.map_apply]
  apply tsum_congr
  intro x
  by_cases hx : event x
  · have hf := (fiber x).mpr hx
    simp only [hf,hx,decide_true,↓reduceIte]
  · have hf : value ≠ f x := fun he => hx ((fiber x).mp he.symm)
    simp [hf,hx]

theorem map_mass_unreachable {Ω : Type r} {γ : Type s} (law : PMF Ω) (f : Ω → γ) (value : γ)
    (unreachable : ∀ x, f x ≠ value) : (law.map f) value = 0 := by
  classical
  rw [PMF.map_apply]
  simp only [ite_eq_right (Ne.symm (unreachable _)),tsum_zero]

/-- Equality of every fixed distinct tuple through the query budget implies
equality of complete adaptive traces, including repeated calls and outputs. -/
theorem trace_law_of_tuple_law [DecidableEq ι] {Ω : Type r} {Ξ : Type s}
    (program : OracleProgram ι β α) (k : Nat) (budget : program.Within k)
    (left : PMF Ω) (right : PMF Ξ) (leftOracle : Ω → ι → β) (rightOracle : Ξ → ι → β)
    (tuples : ∀ (t : Nat) (points : Fin t → ι), Function.Injective points → t ≤ k →
      left.map (fun seed i => leftOracle seed (points i)) =
        right.map (fun seed i => rightOracle seed (points i))) :
    left.map (fun seed => program.trace (leftOracle seed)) =
      right.map (fun seed => program.trace (rightOracle seed)) := by
  classical
  ext result
  by_cases reachable : ∃ reference : ι → β, program.trace reference = result
  · obtain ⟨reference,hresult⟩ := reachable
    let visited := footprint (program.trace reference)
    let enumeration : visited ≃ Fin visited.card := Fintype.equivFinOfCardEq (Fintype.card_coe visited)
    let points (i : Fin visited.card) : ι := (enumeration.symm i).val
    have distinct : Function.Injective points := Subtype.val_injective.comp enumeration.symm.injective
    have fiber (oracle : ι → β) : program.trace oracle = result ↔
        (fun i => oracle (points i)) = (fun i => reference (points i)) := by
      rw [← hresult,program.trace_eq_iff]
      constructor
      · intro h
        funext i
        exact h (points i) (enumeration.symm i).property
      · intro h point hpoint
        let i := enumeration ⟨point,hpoint⟩
        have hi : points i = point := congrArg Subtype.val (enumeration.symm_apply_apply ⟨point,hpoint⟩)
        simpa only [hi] using congrFun h i
    have htuple := tuples visited.card points distinct (budget reference)
    let test (values : Fin visited.card → β) : Bool := decide (values = fun i => reference (points i))
    have htest := congrArg (fun law : PMF (Fin visited.card → β) => law.map test) htuple
    simp only [PMF.map_comp,Function.comp_def] at htest
    calc
      _ = (left.map (fun seed => test (fun i => leftOracle seed (points i)))) true :=
        map_mass_from_fiber left _ result _ (fun seed => fiber (leftOracle seed))
      _ = (right.map (fun seed => test (fun i => rightOracle seed (points i)))) true :=
        congrArg (fun law : PMF Bool => law true) htest
      _ = _ := (map_mass_from_fiber right _ result _ (fun seed => fiber (rightOracle seed))).symm
  · rw [map_mass_unreachable left _ result (fun seed h => reachable ⟨leftOracle seed,h⟩),
      map_mass_unreachable right _ result (fun seed h => reachable ⟨rightOracle seed,h⟩)]

theorem run_law_of_tuple_law [DecidableEq ι] {Ω : Type r} {Ξ : Type s}
    (program : OracleProgram ι β α) (k : Nat) (budget : program.Within k)
    (left : PMF Ω) (right : PMF Ξ) (leftOracle : Ω → ι → β) (rightOracle : Ξ → ι → β)
    (tuples : ∀ (t : Nat) (points : Fin t → ι), Function.Injective points → t ≤ k →
      left.map (fun seed i => leftOracle seed (points i)) =
        right.map (fun seed i => rightOracle seed (points i))) :
    left.map (fun seed => program.run (leftOracle seed)) =
      right.map (fun seed => program.run (rightOracle seed)) := by
  have h := congrArg (fun law : PMF (List (ι × β) × α) => law.map Prod.snd)
    (trace_law_of_tuple_law program k budget left right leftOracle rightOracle tuples)
  simpa only [PMF.map_comp,Function.comp_def,← run_eq_trace_value] using h

/-- A uniform random function on the complete finite query domain. This is
the reference law, not an implementation allocating the full table. -/
noncomputable def randomFunctionLaw (q : Nat) (hq : 0 < q) : PMF (Fin q → Fin q) :=
  (FinitePolynomial.seedProgram q hq q).law

theorem polynomial_trace_law {F : Type} [Field F] {q k : Nat}
    (encoding : Fin q ≃ F) (hq : 0 < q) (hk : k ≤ q)
    (program : OracleProgram (Fin q) (Fin q) α) (budget : program.Within k) :
    (FinitePolynomial.seedProgram q hq k).law.map
      (fun coefficients => program.trace (FinitePolynomial.index encoding coefficients)) =
      (randomFunctionLaw q hq).map (fun oracle => program.trace oracle) := by
  apply trace_law_of_tuple_law program k budget
  intro t points distinct ht
  exact (FinitePolynomial.limited_tuple_law encoding hq points distinct ht hk).trans
    (FinitePolynomial.uniform_projection_law hq ⟨points,distinct⟩).symm

/-- Complete adaptive traces of the actual native binary-field counter agree
with a uniform random function through twice the source-word count. -/
theorem binary_trace_law (n : Nat) (hn : n*2 ≤ BinaryGenerator.cardinal)
    (program : OracleProgram (Fin BinaryGenerator.cardinal) (Fin BinaryGenerator.cardinal) α)
    (budget : program.Within (n*2)) :
    (EntropyVector.seedProgram n).law.map
      (fun words => program.trace (BinaryGenerator.seededIndex words)) =
      (randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
        (fun oracle => program.trace oracle) := by
  apply trace_law_of_tuple_law program (n*2) budget
  intro t points distinct ht
  exact (BinaryGenerator.tuple_law points distinct ht hn).trans
    (FinitePolynomial.uniform_projection_law BinaryGenerator.cardinal_positive ⟨points,distinct⟩).symm

theorem binary_source_transfer (n : Nat) (hn : n*2 ≤ BinaryGenerator.cardinal)
    (program : OracleProgram (Fin BinaryGenerator.cardinal) (Fin BinaryGenerator.cardinal) α)
    (budget : program.Within (n*2)) (source : PMF (EntropyVector.Words n)) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram n).law scale slack) :
    LawApproximation (source.map (fun words => program.trace (BinaryGenerator.seededIndex words)))
      ((randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
        (fun oracle => program.trace oracle)) scale slack := by
  have h := hsource.map (fun words => program.trace (BinaryGenerator.seededIndex words))
  rw [binary_trace_law n hn program budget] at h
  exact h

/-- Query the first reply, then repeat the initial query. The second site is
chosen from data observed during this same execution. -/
def adaptiveReplay {q : Nat} (origin : Fin q) :
    OracleProgram (Fin q) (Fin q) (Fin q × Fin q × Fin q) :=
  .query origin fun first => .query first fun second =>
    .query origin fun again => .pure (first,second,again)

theorem adaptiveReplay_within {q : Nat} (origin : Fin q) : (adaptiveReplay origin).Within 2 := by
  intro oracle
  have hsubset : footprint ((adaptiveReplay origin).trace oracle) ⊆ {origin,oracle origin} := by
    intro i hi
    simpa [adaptiveReplay,trace,footprint,or_comm] using hi
  exact (Finset.card_le_card hsubset).trans Finset.card_le_two

theorem adaptiveReplay_reuses {q : Nat} (origin : Fin q) (oracle : Fin q → Fin q) :
    ((adaptiveReplay origin).run oracle).2.2 = ((adaptiveReplay origin).run oracle).1 := rfl

theorem adaptiveReplay_binary_law (origin : Fin BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram 1).law.map (fun words =>
      (adaptiveReplay origin).trace (BinaryGenerator.seededIndex words)) =
      (randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
        (fun oracle => (adaptiveReplay origin).trace oracle) :=
  binary_trace_law 1 (by decide) (adaptiveReplay origin) (adaptiveReplay_within origin)

end OracleProgram
end Stochastic
