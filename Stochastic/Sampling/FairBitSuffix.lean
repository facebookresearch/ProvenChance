-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.FairBitStream
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
namespace Stochastic.FairBitStream
open MeasureTheory ProbabilityTheory

def suffix (n : Nat) (bits : Nat → Bool) : Nat → Bool := fun i => bits (n+i)

theorem measurable_suffix (n : Nat) : Measurable (suffix n) :=
  Measurable.of_eval (fun i => measurable_pi_apply (n+i))

theorem suffix_law (n : Nat) : measure.map (suffix n) = measure := by
  unfold measure suffix
  exact Measure.map_infinitePi_infinitePi_of_inj (fun i j h => Nat.add_left_cancel h)

theorem prefix_suffix_independent (n : Nat) : IndepFun (take n) (suffix n) measure := by
  let S : Set Nat := {i | i < n}
  let T : Set Nat := {i | n ≤ i}
  have hd : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    exact Nat.not_lt_of_ge hj hi
  have hcoord : iIndepFun (fun i : Nat => fun bits : Nat → Bool => bits i) measure := by
    exact iIndepFun_infinitePi (X := fun _ bit => bit) (fun _ => measurable_id)
  have h := hcoord.indepFun_set S T hd (fun i => measurable_pi_apply i)
  let front : (S → Bool) → Fin n → Bool := fun bits i => bits ⟨i.val,i.isLt⟩
  let back : (T → Bool) → Nat → Bool := fun bits i => bits ⟨n+i,by change n ≤ n+i; omega⟩
  have hf : Measurable front := Measurable.of_eval (fun i => measurable_pi_apply (⟨i.val,i.isLt⟩ : S))
  have hb : Measurable back := Measurable.of_eval
    (fun i => measurable_pi_apply (⟨n+i,by change n ≤ n+i; omega⟩ : T))
  exact h.comp hf hb

/-- A measurable event determined by the first n bits factors from every
measurable event of the unused infinite suffix. -/
theorem cylinder_suffix_factor (n : Nat) (A : Set (Fin n → Bool)) (B : Set (Nat → Bool))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    measure ((take n ⁻¹' A) ∩ (suffix n ⁻¹' B)) = measure (take n ⁻¹' A)*measure B := by
  have h := (prefix_suffix_independent n).measure_inter_preimage_eq_mul A B hA hB
  rw [← Measure.map_apply (measurable_suffix n) hB,suffix_law] at h
  exact h

end Stochastic.FairBitStream
