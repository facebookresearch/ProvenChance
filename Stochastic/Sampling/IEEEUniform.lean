-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.DyadicCells
public import Stochastic.Numeric.IEEEUnitOrder
public import Stochastic.Numeric.IEEEUnitEncoding

@[expose] public section

-- Binary64 has subnormal cells whose exact denominators use 1074/1075 bits.
set_option exponentiation.threshold 2048

/-! Exact binary64 unit-interval samplers from a complete 17-word entropy
source. All 1074/1075 selected bits have proved fair joint laws. Native
outputs use `Float.ofBits`; no floating arithmetic or small uniform grid is
substituted for the rounding pushforward. -/

namespace Stochastic

instance : MeasurableSpace Float := ⊤
instance : DiscreteMeasurableSpace Float := ⟨fun _ => trivial⟩

namespace IEEEUniform

open MeasureTheory
open Numeric.IEEEUnit
open scoped ENNReal

def downPartition : DyadicCells.Partition where
  cells := oneCode
  total := 2^1074
  fuel := 64
  cut := ticks
  cells_positive := by decide
  total_positive := Nat.two_pow_pos _
  enough := by decide
  zero := ticks_zero
  endpoint := ticks_one
  strict := by
    intro i j hij _
    exact ticks_strictMono hij

def downCode (ticket : Fin (2^1074)) : Code :=
  ((downPartition.native ticket).castLE (Nat.le_succ oneCode))

def down (source : EntropyVector.Words 17) : Float :=
  native (downCode (EntropyBits.ticket 1074 (by decide) source))

noncomputable def roundDownCode (x : ℝ) : Code :=
  (downPartition.ideal x).castLE (Nat.le_succ oneCode)

noncomputable def roundDown (x : ℝ) : Float := native (roundDownCode x)

theorem down_finite (source : EntropyVector.Words 17) : (down source).isFinite = true :=
  finite _

theorem down_bits (source : EntropyVector.Words 17) :
    (down source).toBits = UInt64.ofNat
      (downPartition.native (EntropyBits.ticket 1074 (by decide) source)).val := native_bits _

theorem down_law :
    ((EntropyVector.seedProgram 17).law.map down).toMeasure =
      Probability.uniformUnit.measure.map roundDown := by
  let output : Fin oneCode → Float := fun code => native (code.castLE (Nat.le_succ oneCode))
  have houtput : Measurable output := Measurable.of_discrete
  have hnative := downPartition.native_law
  dsimp only [downPartition] at hnative
  change ((EntropyVector.seedProgram 17).law.map
    (output ∘ downPartition.native ∘ EntropyBits.ticket 1074 (by decide))).toMeasure = _
  dsimp only [downPartition]
  with_unfolding_all
    rw [← PMF.map_comp, ← PMF.map_comp, EntropyBits.ticket_law, Program.law_uniform,
      ← PMF.toMeasure_map _ _ (Measurable.of_discrete)]
  calc
    _ = (Probability.uniformUnit.measure.map downPartition.ideal).map output :=
      congrArg (fun law : Measure (Fin oneCode) => law.map output) hnative
    _ = Probability.uniformUnit.measure.map (output ∘ downPartition.ideal) :=
      AEMeasurable.map_map_of_aemeasurable houtput.aemeasurable downPartition.aemeasurable_ideal
    _ = Probability.uniformUnit.measure.map roundDown := rfl

theorem roundDown_cell (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (value (roundDownCode x) : ℝ) ≤ x ∧
      x < ((ticks ((roundDownCode x).val+1) : Nat) : ℝ)/(2^(1074 : Nat) : ℝ) := by
  have h := downPartition.ideal_cell x hx
  change (ticks (roundDownCode x).val : ℝ)/(2^1074 : Nat) ≤ x ∧
    x < (ticks ((roundDownCode x).val+1) : ℝ)/(2^1074 : Nat) at h
  simpa only [value, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_pow,
    Nat.cast_ofNat] using h

/-- Midpoints measured in half-subnormal ticks. Zero and one have their
truncated endpoint cells, while every interior cell uses adjacent midpoints. -/
def nearestCut (i : Nat) : Nat :=
  if i = 0 then 0 else if i ≤ oneCode then ticks (i-1)+ticks i else 2^1075

theorem nearestCut_strict {i j : Nat} (hij : i < j) (hj : j ≤ oneCode+1) :
    nearestCut i < nearestCut j := by
  have htotal : 2^(1075 : Nat) = 2*2^(1074 : Nat) := by rw [pow_succ, Nat.mul_comm]
  by_cases hjc : j ≤ oneCode
  · have hj0 : j ≠ 0 := by omega
    simp only [nearestCut, hj0, hjc, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst i
      simp only [↓reduceIte]
      have hp := ticks_strictMono (show 0 < j by omega)
      rw [ticks_zero] at hp
      omega
    · have hic : i ≤ oneCode := by omega
      simp only [hi0, hic, ↓reduceIte]
      have hleft := ticks_strictMono (show i-1 < j-1 by omega)
      have hright := ticks_strictMono hij
      omega
  · have hj0 : j ≠ 0 := by omega
    simp only [nearestCut, hj0, hjc, ↓reduceIte, htotal]
    by_cases hi0 : i = 0
    · subst i
      simp only [↓reduceIte]
      exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    · have hic : i ≤ oneCode := by omega
      simp only [hi0, hic, ↓reduceIte]
      have hleft := ticks_strictMono (show i-1 < oneCode by omega)
      rw [ticks_one] at hleft
      have hright := ticks_le_one hic
      omega

def nearestPartition : DyadicCells.Partition where
  cells := oneCode+1
  total := 2^1075
  fuel := 64
  cut := nearestCut
  cells_positive := Nat.zero_lt_succ _
  total_positive := Nat.two_pow_pos _
  enough := by decide
  zero := by simp [nearestCut]
  endpoint := by simp [nearestCut]
  strict := by
    intro i j hij hj
    exact nearestCut_strict hij hj

def nearestCode (ticket : Fin (2^1075)) : Code := nearestPartition.native ticket

def nearest (source : EntropyVector.Words 17) : Float :=
  native (nearestCode (EntropyBits.ticket 1075 (by decide) source))

/-- Right-continuous nearest rounding. The later tie-even correction changes
only finitely many real inputs and consequently does not change this law. -/
noncomputable def roundNearestRightCode (x : ℝ) : Code := nearestPartition.ideal x

noncomputable def roundNearestRight (x : ℝ) : Float := native (roundNearestRightCode x)

theorem nearest_finite (source : EntropyVector.Words 17) : (nearest source).isFinite = true :=
  finite _

theorem nearest_bits (source : EntropyVector.Words 17) :
    (nearest source).toBits = UInt64.ofNat
      (nearestPartition.native (EntropyBits.ticket 1075 (by decide) source)).val := native_bits _

theorem nearest_right_law :
    ((EntropyVector.seedProgram 17).law.map nearest).toMeasure =
      Probability.uniformUnit.measure.map roundNearestRight := by
  have houtput : Measurable (native : Code → Float) := Measurable.of_discrete
  have hnative := nearestPartition.native_law
  dsimp only [nearestPartition] at hnative
  change ((EntropyVector.seedProgram 17).law.map
    (native ∘ nearestPartition.native ∘ EntropyBits.ticket 1075 (by decide))).toMeasure = _
  dsimp only [nearestPartition]
  with_unfolding_all
    rw [← PMF.map_comp, ← PMF.map_comp, EntropyBits.ticket_law, Program.law_uniform,
      ← PMF.toMeasure_map _ _ (Measurable.of_discrete)]
  calc
    _ = (Probability.uniformUnit.measure.map nearestPartition.ideal).map native :=
      congrArg (fun law : Measure Code => law.map native) hnative
    _ = Probability.uniformUnit.measure.map (native ∘ nearestPartition.ideal) :=
      AEMeasurable.map_map_of_aemeasurable houtput.aemeasurable nearestPartition.aemeasurable_ideal
    _ = Probability.uniformUnit.measure.map roundNearestRight := rfl

end IEEEUniform
end Stochastic
