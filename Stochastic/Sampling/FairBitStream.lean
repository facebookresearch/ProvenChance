-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BitProgram
public import Mathlib.Probability.ProductMeasure

@[expose] public section
namespace Stochastic.FairBitStream
open MeasureTheory

noncomputable def measure : Measure (Nat → Bool) :=
  Measure.infinitePi (fun _ : Nat => Program.coin.law.toMeasure)

instance : IsProbabilityMeasure measure := by
  unfold measure
  infer_instance

def take (n : Nat) (bits : Nat → Bool) : Fin n → Bool := fun i => bits i.val

theorem measurable_prefix (n : Nat) : Measurable (take n) :=
  Measurable.of_eval (fun i => measurable_pi_apply i.val)

def rangeEquiv (n : Nat) : Fin n ≃ (Finset.range n) :=
  Fin.equivSubtype.trans (Equiv.subtypeEquivRight (fun i => by simp only [Finset.mem_range]))

theorem rangeEquiv_value (n : Nat) (i : Fin n) : (rangeEquiv n i).val = i.val := rfl

/-- Every finite take of the constructed infinite fair-bit source has
exactly the same joint law as the bounded program's independent coin draws. -/
theorem prefix_law (n : Nat) :
    measure.map (take n) = (Program.iid n Program.coin).law.toMeasure := by
  let I := Finset.range n
  let e := rangeEquiv n
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Bool) e.symm
  have hc : take n = g ∘ I.restrict := by
    funext bits i
    change bits i.val = bits (e i).val
    rfl
  have hI : Measurable (I.restrict : (Nat → Bool) → (I → Bool)) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.val)
  rw [hc,← Measure.map_map g.measurable hI]
  unfold measure
  rw [Measure.infinitePi_map_restrict,Program.law_iid_toMeasure]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n => Program.coin.law.toMeasure) e.symm).map_eq

variable {α : Type} [MeasurableSpace α] {n : Nat}

theorem measurable_run (p : BitProgram α n) :
    Measurable (fun bits => BitProgram.run p (take n bits)) :=
  (measurable_of_finite (BitProgram.run p)).comp (measurable_prefix n)

theorem run_law (p : BitProgram α n) :
    measure.map (fun bits => BitProgram.run p (take n bits)) =
      (BitProgram.evaluation p).law.toMeasure := by
  change measure.map (BitProgram.run p ∘ take n) = _
  rw [← Measure.map_map (measurable_of_finite _) (measurable_prefix n),prefix_law,
    PMF.toMeasure_map _ _ (measurable_of_finite _),BitProgram.law]

theorem value_law (p : BitProgram α n) :
    measure.map (fun bits => (BitProgram.run p (take n bits)).1) =
      (BitProgram.program p).law.toMeasure := by
  change measure.map ((fun bits => (BitProgram.run p bits).1) ∘ take n) = _
  rw [← Measure.map_map (measurable_of_finite _) (measurable_prefix n),prefix_law,
    PMF.toMeasure_map _ _ (measurable_of_finite _),BitProgram.value_law]


end Stochastic.FairBitStream
