-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.WordCircuit.Reindex
public import Stochastic.Randomness.ComputationalSource
public import Stochastic.Randomness.EntropyVector
public import Mathlib.Probability.Independence.InfinitePi
@[expose] public section

namespace Stochastic.WordOracle
open MeasureTheory

abbrev domain : Nat := 2^35
abbrev Oracle := Fin domain → UInt64

def queries {W R : Nat} : WordCircuit.Code W R → Nat
  | .halt _ => 0
  | .step _ operation next => (match operation with | .input _ => 1 | _ => 0) + queries next

theorem queries_le_work {W R : Nat} (code : WordCircuit.Code W R) : queries code ≤ code.work := by
  induction code with
  | halt output => simp [queries, WordCircuit.Code.work]
  | step destination operation next ih =>
      have positive := operation.work_positive
      cases operation <;> simp only [queries, WordCircuit.Code.work, WordCircuit.Operation.work] <;> omega

theorem queries_reindex {W V R : Nat} (f : Fin W → Fin V) (code : WordCircuit.Code W R) :
    queries (code.reindex f) = queries code := by
  induction code with
  | halt output => rfl
  | step destination operation next ih =>
      cases operation <;> simp only [WordCircuit.Code.reindex, WordCircuit.Operation.reindex, queries, ih]

/-- A nonadaptive word-oracle adversary executes the closed word instruction
set. Each input operation is one oracle query. Seven extra units charge the
whole eight-word block delivered by a ChaCha oracle, even if one lane is used.
No domain-sized input vector is materialized or charged as pre-delivered. -/
def cost {R : Nat} (code : WordCircuit.Code domain R) : Nat := R + code.work + 7*queries code

/-- The oracle budget bounds the whole circuit description independently of
the size of the address domain. No domain-sized input charge is used here. -/
theorem description_bounded {R : Nat} (code : WordCircuit.Code domain R) :
    code.instructions ≤ cost code := by
  suffices code.instructions ≤ code.work by
    exact Nat.le_trans this (by simp only [cost]; omega)
  induction code with
  | halt output => simp [WordCircuit.Code.instructions, WordCircuit.Code.work]
  | step destination operation next ih =>
      have positive := operation.work_positive
      simp only [WordCircuit.Code.instructions, WordCircuit.Code.work]
      omega

def compile {W R : Nat} (horizon : W ≤ domain) (code : WordCircuit.Code W R) :
    WordCircuit.Code domain R := code.reindex (Fin.castLE horizon)

theorem compile_run {W R : Nat} (horizon : W ≤ domain) (code : WordCircuit.Code W R) (oracle : Oracle) :
    (compile horizon code).run oracle = code.run (oracle ∘ Fin.castLE horizon) := by
  exact WordCircuit.Code.execute_reindex (Fin.castLE horizon) oracle code (Vector.replicate R 0)

theorem compile_cost {W R : Nat} (horizon : W ≤ domain) (code : WordCircuit.Code W R) :
    cost (compile horizon code) + W = code.cost + 7*queries code := by
  simp only [cost, compile, WordCircuit.Code.work_reindex, queries_reindex, WordCircuit.Code.cost]
  omega

theorem compile_budget {W R : Nat} (horizon : W ≤ domain) (code : WordCircuit.Code W R)
    (time : Nat) (bounded : code.cost ≤ time) :
    cost (compile horizon code) ≤ 8*time ∧ queries (compile horizon code) ≤ time := by
  have queries_bound := queries_le_work code
  have work_bound : code.work ≤ code.cost := by simp only [WordCircuit.Code.cost]; omega
  have equation := compile_cost horizon code
  have same := queries_reindex (Fin.castLE horizon) code
  change queries (compile horizon code) = queries code at same
  constructor <;> omega

/-- The ideal PRF oracle assigns independent uniform words to every distinct
address. It is a measure-theoretic experiment, not a native allocation. -/
noncomputable def ideal : Measure Oracle :=
  Measure.infinitePi (fun _ : Fin domain => SplitMix.seedProgram.law.toMeasure)

instance ideal_probability : IsProbabilityMeasure ideal := by
  unfold ideal
  infer_instance

theorem prefix_law {W : Nat} (horizon : W ≤ domain) :
    ideal.map (fun oracle : Oracle => oracle ∘ Fin.castLE horizon) =
      (EntropyVector.seedProgram W).law.toMeasure := by
  unfold ideal
  simp only [Function.comp_def]
  rw [Measure.map_infinitePi_infinitePi_of_inj (Fin.castLE_injective horizon),
    Measure.infinitePi_eq_pi, EntropyVector.seedProgram, Program.law_iid_toMeasure]

local instance : Finite UInt64 := Finite.of_equiv (Fin UInt64.size) SplitMix.finEquiv.symm

@[fun_prop] theorem measurable_run {W R : Nat} (code : WordCircuit.Code W R) : Measurable code.run :=
  measurable_of_finite _

theorem pmf_acceptance {Ω : Type*} [MeasurableSpace Ω] (law : PMF Ω)
    (test : Ω → Bool) (measurable : Measurable test) :
    ((law.map test) true).toReal = law.toMeasure.real {sample | test sample = true} := by
  rw [← PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
    ← PMF.toMeasure_map _ _ measurable, Measure.map_apply measurable (measurableSet_singleton true)]
  rfl

theorem ideal_acceptance {W R : Nat} (horizon : W ≤ domain) (code : WordCircuit.Code W R) :
    ideal.real {oracle | (compile horizon code).run oracle = true} =
      ComputationalSource.acceptance (EntropyVector.seedProgram W).law code := by
  rw [ComputationalSource.acceptance, pmf_acceptance _ _ (measurable_run code)]
  have mapped : ideal.map (fun oracle : Oracle => oracle ∘ Fin.castLE horizon) =
      (EntropyVector.seedProgram W).law.toMeasure := prefix_law horizon
  rw [← mapped]
  simp only [Measure.real]
  rw [Measure.map_apply (by fun_prop) (measurableSet_eq_fun (measurable_run code) measurable_const)]
  have same : {oracle : Oracle | (compile horizon code).run oracle = true} =
      (fun oracle => oracle ∘ Fin.castLE horizon) ⁻¹' {words | code.run words = true} := by
    ext oracle
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, compile_run]
  rw [same]

end Stochastic.WordOracle
