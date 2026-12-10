-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.Agreement
public import Stochastic.Watermark.Window.Erasure
public import Stochastic.Randomness.TotalVariation
@[expose] public section
namespace Stochastic.WatermarkWindow
open MeasureTheory
open scoped ENNReal

/-- A single common source couples complete outputs, so one bad-trace
probability controls every event without an output-cardinality multiplier. -/
theorem map_agreement_bound {Ω α : Type} (law : PMF Ω) (left right : Ω → α) (bad : Set Ω)
    (agreement : ∀ source, source∉bad → left source=right source) :
    LawApproximation (law.map left) (law.map right) 1 (law.toOuterMeasure bad) := by
  constructor
  intro event
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply,one_mul]
  calc
    _ ≤ law.toOuterMeasure ((right ⁻¹' event)∪bad) := by
      apply OuterMeasure.mono
      intro source member
      by_cases escaped : source∈bad
      · exact Or.inr escaped
      · exact Or.inl (by simpa only [Set.mem_preimage,agreement source escaped] using member)
    _ ≤ law.toOuterMeasure (right ⁻¹' event)+law.toOuterMeasure bad :=
      measure_union_le (μ := law.toOuterMeasure) _ _

def output {Context Token Word : Type} [DecidableEq Context]
    (horizon window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) : List Token :=
  (liveRun window context kernel oracle horizon 0 initial.live).history

def globalOutput {Context Token Word : Type} [DecidableEq Context]
    (horizon window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) : List Token :=
  (globalRun window context kernel oracle horizon 0 initial).history

def escape {Context Token Word : Type} [DecidableEq Context]
    (horizon window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) : Bool :=
  (run window context kernel oracle horizon 0 initial).escaped

theorem output_agreement {Context Token Word : Type} [DecidableEq Context]
    (horizon window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (unescaped : escape horizon window context kernel oracle=false) :
    output horizon window context kernel oracle=globalOutput horizon window context kernel oracle := by
  unfold output globalOutput
  rw [← run_live]
  exact congrArg State.history (run_eq_global_of_unescaped window context kernel oracle horizon 0 initial initial_valid unescaped)

/-- The actual bounded-cache generation law differs from its globally
deduplicated reference only on the proved evicted-context-repeat event. -/
theorem output_approximation {Context Token Word Ω : Type} [DecidableEq Context]
    (horizon window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (law : PMF Ω) (key : Ω → Context ⊕ Nat → Word) :
    LawApproximation (law.map (fun source => output horizon window context kernel (key source)))
      (law.map (fun source => globalOutput horizon window context kernel (key source))) 1
      (law.toOuterMeasure {source | escape horizon window context kernel (key source)=true}) := by
  apply map_agreement_bound
  intro source outside
  have unescaped : escape horizon window context kernel (key source)=false := by
    cases flag : escape horizon window context kernel (key source) with
    | false => rfl
    | true => exact False.elim (outside flag)
  exact output_agreement horizon window context kernel (key source) unescaped

/-- Kernel approximation error composes once with the whole-trace window
escape probability. The reference kernel certificate keeps the model law explicit. -/
theorem output_model_approximation {Context Token Word Ω : Type} [DecidableEq Context]
    (horizon window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (law : PMF Ω) (key : Ω → Context ⊕ Nat → Word) (model : PMF (List Token)) (kernelError : ENNReal)
    (kernelCertificate : LawApproximation
      (law.map (fun source => globalOutput horizon window context kernel (key source))) model 1 kernelError) :
    LawApproximation (law.map (fun source => output horizon window context kernel (key source))) model 1
      (law.toOuterMeasure {source | escape horizon window context kernel (key source)=true}+kernelError) := by
  simpa only [one_mul,mul_one] using
    (output_approximation horizon window context kernel law key).trans kernelCertificate

/-- The customary probability-TV convention is bounded by the exact
probability of a context repeat outside the runtime cache. -/
theorem output_tv {Context Token Word Ω : Type} [DecidableEq Context]
    [MeasurableSpace (List Token)] [MeasurableSingletonClass (List Token)]
    (horizon window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (law : PMF Ω) (key : Ω → Context ⊕ Nat → Word) :
    tvDist (law.map (fun source => output horizon window context kernel (key source))).toMeasure
      (law.map (fun source => globalOutput horizon window context kernel (key source))).toMeasure/2 ≤
      (law.toOuterMeasure {source | escape horizon window context kernel (key source)=true}).toReal := by
  have finite : law.toOuterMeasure {source | escape horizon window context kernel (key source)=true}≠∞ :=
    ne_of_lt ((LawApproximation.probability_le_one law _).trans_lt (by simp))
  apply LawApproximation.probability_tv_le _ ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal finite]
  exact output_approximation horizon window context kernel law key

end Stochastic.WatermarkWindow
