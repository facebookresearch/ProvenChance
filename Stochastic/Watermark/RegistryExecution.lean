-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Registry
@[expose] public section

namespace Stochastic.WatermarkRegistry

theorem Registry.identifiers_lookup {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n : Nat} (document : WatermarkDetector.Plan Context n)
    (identifiers : Vector (Fin BinaryGenerator.cardinal) (n+1))
    (h : registry.identifiers document = some identifiers) (i : Fin (n+1)) :
    registry.lookup (document.at i) = some identifiers[i.val] := by
  unfold Registry.identifiers at h
  split at h
  · rename_i hp
    have he := Option.some.inj h
    subst identifiers
    simpa only [Vector.getElem_ofFn] using! Option.eq_some_of_isSome (hp i)
  · contradiction

theorem Registry.identifiers_injective {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n : Nat} (document : WatermarkDetector.Plan Context n)
    (identifiers : Vector (Fin BinaryGenerator.cardinal) (n+1))
    (h : registry.identifiers document = some identifiers) :
    Function.Injective (fun i : Fin (n+1) => identifiers[i.val]) := by
  intro i j he
  have hi := registry.identifiers_lookup document identifiers h i
  have hj := registry.identifiers_lookup document identifiers h j
  dsimp only at he
  rw [← he] at hj
  exact document.at_injective (registry.lookup_injective _ _ _ hi hj)

/-- Shared registry lookup constructs the actual indexed plan with a proof of
collision freedom. Missing contexts remain an explicit rejection. -/
def Registry.planFor {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W) :
    Option (WatermarkPolynomialIndexed.Plan Context n W) :=
  match h : registry.identifiers base.document with
  | none => none
  | some ids => some ⟨base,ids,registry.identifiers_injective base.document ids h⟩

def Registry.fromSource {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W) (reader : USize → IO ByteArray) : IO (Option Float) := do
  match registry.planFor base with
  | none => return none
  | some plan =>
      let source ← EntropyVector.fromSource reader W
      return some (WatermarkPolynomialIndexed.native plan source)

def Registry.evaluate {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W) (source : EntropyVector.Words W) : Option Float :=
  (registry.planFor base).map (fun plan => WatermarkPolynomialIndexed.native plan source)

/-- Every admitted evaluation point identifies the actual full context in
the shared registry, rather than its position in this document. -/
theorem Registry.planFor_lookup {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W)
    (plan : WatermarkPolynomialIndexed.Plan Context n W)
    (h : registry.planFor base = some plan) (i : Fin (n+1)) :
    registry.lookup (plan.base.document.at i) = some plan.identifiers[i.val] := by
  unfold Registry.planFor at h
  split at h
  · contradiction
  · rename_i identifiers hids
    have hp := Option.some.inj h
    subst plan
    exact registry.identifiers_lookup base.document identifiers hids i

/-- A missing registry entry is not a positive detection. The complete option
output is calibrated without conditioning on successful lookup. -/
theorem Registry.evaluate_calibrated {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | ∃ output,
      registry.evaluate base source = some output ∧ Numeric.IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha := by
  cases hp : registry.planFor base with
  | none =>
      have he : {source | ∃ output, registry.evaluate base source = some output ∧ Numeric.IEEE.real output ≤ alpha} = ∅ := by
        ext source
        simp only [Registry.evaluate,hp,Option.map_none,reduceCtorEq,false_and,exists_false,
          Set.mem_ofPred_eq,Set.mem_empty_iff_false]
      rw [he]
      simp only [MeasureTheory.measure_empty]
      exact zero_le
  | some plan =>
      have he : {source | ∃ output, registry.evaluate base source = some output ∧ Numeric.IEEE.real output ≤ alpha} =
          {source | Numeric.IEEE.real (WatermarkPolynomialIndexed.native plan source) ≤ alpha} := by
        ext source
        simp only [Registry.evaluate,hp,Option.map_some,Option.some.injEq,exists_eq_left',Set.mem_ofPred_eq]
      rw [he]
      exact WatermarkPolynomialIndexed.calibrated plan alpha h0 h1

end Stochastic.WatermarkRegistry
