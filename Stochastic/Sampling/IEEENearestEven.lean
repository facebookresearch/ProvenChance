-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEUniform

@[expose] public section

set_option exponentiation.threshold 2048

/-! Nearest-even has a genuine tie rule as well as an almost-everywhere law
identity. Its returned value is proved nearest among all nonnegative IEEE
encodings from zero through one. -/

namespace Stochastic.IEEEUniform

open MeasureTheory
open Numeric.IEEEUnit

def predecessor (code : Code) : Code := ⟨code.val-1, by have := code.isLt; omega⟩

def successor (code : Code) (h : code.val < oneCode) : Code := ⟨code.val+1, by omega⟩

def boundary (code : Code) : ℚ :=
  ((ticks (code.val-1)+ticks code.val : Nat) : ℚ)/2^(1075 : Nat)

theorem midpoint_ticks (left right : Code) :
    (((ticks left.val+ticks right.val : Nat) : ℝ)/(2^(1075 : Nat) : ℝ)) =
      ((value left : ℝ)+(value right : ℝ))/2 := by
  simp only [value, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_add]
  rw [pow_succ, div_mul_eq_div_div, add_div]

theorem boundary_midpoint (code : Code) :
    (boundary code : ℝ) = ((value (predecessor code) : ℝ)+(value code : ℝ))/2 := by
  rw [← midpoint_ticks]
  push_cast [boundary, predecessor]
  with_unfolding_all rfl

theorem right_neighbors (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (0 < (roundNearestRightCode x).val →
      ((value (predecessor (roundNearestRightCode x)) : ℝ)+value (roundNearestRightCode x))/2 ≤ x) ∧
    (∀ h : (roundNearestRightCode x).val < oneCode,
      x ≤ ((value (roundNearestRightCode x) : ℝ)+value (successor (roundNearestRightCode x) h))/2) := by
  have h := nearestPartition.ideal_cell x hx
  change (nearestCut (roundNearestRightCode x).val : ℝ)/(2^1075 : Nat) ≤ x ∧
    x < (nearestCut ((roundNearestRightCode x).val+1) : ℝ)/(2^1075 : Nat) at h
  constructor
  · intro hp
    have hc : (roundNearestRightCode x).val ≤ oneCode := by have := (roundNearestRightCode x).isLt; omega
    simp only [nearestCut, Nat.ne_zero_of_lt hp, hc, ↓reduceIte] at h
    simpa only [← midpoint_ticks, predecessor, Nat.cast_pow, Nat.cast_ofNat] using h.1
  · intro hc
    have hp : (roundNearestRightCode x).val+1 ≠ 0 := by omega
    have hb : (roundNearestRightCode x).val+1 ≤ oneCode := by omega
    simp only [nearestCut, hp, hb, ↓reduceIte] at h
    simpa only [← midpoint_ticks, successor, Nat.cast_pow, Nat.cast_ofNat, Nat.add_sub_cancel] using h.2.le

theorem right_nearest (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) (other : Code) :
    |x-(value (roundNearestRightCode x) : ℝ)| ≤ |x-(value other : ℝ)| := by
  have hneighbors := right_neighbors x hx
  let code := roundNearestRightCode x
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs]
  rcases lt_trichotomy other.val code.val with hlt | he | hgt
  · have hp : 0 < code.val := by omega
    have hb : other ≤ predecessor code := by change other.val ≤ code.val-1; omega
    have hva : (value other : ℝ) ≤ value (predecessor code) :=
      by exact_mod_cast value_strictMono.monotone hb
    have hvc : (value other : ℝ) ≤ value code :=
      by exact_mod_cast value_strictMono.monotone hlt.le
    have hm := hneighbors.1 hp
    have hh : 0 ≤ 2*x-(value code : ℝ)-(value other : ℝ) := by dsimp [code] at *; linarith
    have hh' := mul_nonneg (sub_nonneg.mpr hvc) hh
    dsimp [code] at *
    nlinarith
  · have hc : other = code := Fin.ext he
    rw [hc]
  · have hp : code.val < oneCode := by have := other.isLt; omega
    have hb : successor code hp ≤ other := by change code.val+1 ≤ other.val; omega
    have hva : (value (successor code hp) : ℝ) ≤ value other :=
      by exact_mod_cast value_strictMono.monotone hb
    have hvc : (value code : ℝ) ≤ value other :=
      by exact_mod_cast value_strictMono.monotone hgt.le
    have hm := hneighbors.2 hp
    have hh : 0 ≤ (value code : ℝ)+(value other : ℝ)-2*x := by dsimp [code] at *; linarith
    have hh' := mul_nonneg (sub_nonneg.mpr hvc) hh
    dsimp [code] at *
    nlinarith

noncomputable def roundNearestEvenCode (x : ℝ) : Code :=
  let code := roundNearestRightCode x
  if 0 < code.val ∧ code.val%2 = 1 ∧ x = (boundary code : ℝ)
  then predecessor code else code

noncomputable def roundNearestEven (x : ℝ) : Float := native (roundNearestEvenCode x)

theorem even_code_ae : roundNearestEvenCode =ᵐ[Probability.uniformUnit.measure] roundNearestRightCode := by
  let : NullSingletonClass Probability.uniformUnit.measure := by
    change NullSingletonClass (volume.restrict (Set.Ico (0 : ℝ) 1))
    infer_instance
  have h := (Set.countable_range (fun q : ℚ => (q : ℝ))).ae_notMem Probability.uniformUnit.measure
  filter_upwards [h] with x hx
  dsimp only [roundNearestEvenCode]
  split
  · rename_i hbad
    exact False.elim (hx ⟨boundary (roundNearestRightCode x),hbad.2.2.symm⟩)
  · rfl

theorem even_ae : roundNearestEven =ᵐ[Probability.uniformUnit.measure] roundNearestRight :=
  even_code_ae.mono (fun _ h => congrArg native h)

theorem nearest_even_law :
    ((EntropyVector.seedProgram 17).law.map nearest).toMeasure =
      Probability.uniformUnit.measure.map roundNearestEven := by
  rw [nearest_right_law]
  exact Measure.map_congr even_ae.symm

/-- The tie adjustment preserves nearest distance at every input, rather
than merely deleting the ties from the statement. -/
theorem even_nearest (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) (other : Code) :
    |x-(value (roundNearestEvenCode x) : ℝ)| ≤ |x-(value other : ℝ)| := by
  dsimp only [roundNearestEvenCode]
  split
  · rename_i hbad
    have hm : x = ((value (predecessor (roundNearestRightCode x)) : ℝ)+
        value (roundNearestRightCode x))/2 := hbad.2.2.trans (boundary_midpoint _)
    have he : |x-(value (predecessor (roundNearestRightCode x)) : ℝ)| =
        |x-(value (roundNearestRightCode x) : ℝ)| := by
      have hi : x-(value (predecessor (roundNearestRightCode x)) : ℝ) =
        -(x-(value (roundNearestRightCode x) : ℝ)) := by linarith
      rw [hi, abs_neg]
    rw [he]
    exact right_nearest x hx other
  · exact right_nearest x hx other

theorem even_finite (x : ℝ) : (roundNearestEven x).isFinite = true := finite _

theorem even_bits (x : ℝ) : (roundNearestEven x).toBits = UInt64.ofNat (roundNearestEvenCode x).val :=
  native_bits _

end Stochastic.IEEEUniform
