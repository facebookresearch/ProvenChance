-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Concentration
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! The dyadic energy argument behind the Rademacher–Menshov maximal
inequality. This argument uses orthogonality, not martingale conditioning. -/

namespace Stochastic.RademacherMenshov

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable def blockSum (x : Nat → ℝ) (offset length : Nat) : ℝ :=
  ∑ i ∈ Finset.range length, x (offset+i)

@[simp] theorem blockSum_zero (x : Nat → ℝ) (offset : Nat) : blockSum x offset 0 = 0 := by
  simp [blockSum]

theorem blockSum_add (x : Nat → ℝ) (offset a b : Nat) :
    blockSum x offset (a+b) = blockSum x offset a + blockSum x (offset+a) b := by
  simp only [blockSum, Finset.sum_range_add, Nat.add_assoc]

noncomputable def energy (x : Nat → ℝ) (offset : Nat) : Nat → ℝ
  | 0 => (blockSum x offset 1)^2
  | depth+1 => (blockSum x offset (2^(depth+1)))^2 +
      energy x offset depth + energy x (offset+2^depth) depth

theorem energy_nonneg (x : Nat → ℝ) (offset depth : Nat) : 0 ≤ energy x offset depth := by
  induction depth generalizing offset with
  | zero => exact sq_nonneg _
  | succ depth ih =>
    exact add_nonneg (add_nonneg (sq_nonneg _) (ih offset)) (ih _)

theorem root_le_energy (x : Nat → ℝ) (offset depth : Nat) :
    (blockSum x offset (2^depth))^2 ≤ energy x offset depth := by
  cases depth with
  | zero => simp [energy]
  | succ depth =>
    change _ ≤ _ + energy x offset depth + energy x (offset+2^depth) depth
    linarith [energy_nonneg x offset depth, energy_nonneg x (offset+2^depth) depth]

private theorem weighted_square (m a b u v : ℝ) (hm : 0 < m)
    (ha : a^2 ≤ u) (hb : b^2 ≤ m*v) : (a+b)^2 ≤ (m+1)*(u+v) := by
  by_contra h
  have hbad : 0 < m * ((a+b)^2 - (m+1)*(u+v)) :=
    mul_pos hm (sub_pos.mpr (lt_of_not_ge h))
  have hu : 0 ≤ m*(m+1)*(u-a^2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ha)
  have hv : 0 ≤ (m+1)*(m*v-b^2) := mul_nonneg (by positivity) (sub_nonneg.mpr hb)
  nlinarith [sq_nonneg (m*a-b)]

/-- Every prefix is bounded by the energy of the complete dyadic tree. The
factor is exactly the number of levels, including the singleton level. -/
theorem prefix_sq_le (x : Nat → ℝ) (offset depth k : Nat) (hk : k ≤ 2^depth) :
    (blockSum x offset k)^2 ≤ ((depth : ℝ)+1) * energy x offset depth := by
  induction depth generalizing offset k with
  | zero =>
    have hk' : k ≤ 1 := by simpa using hk
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · simp [energy, sq_nonneg]
    · simp [energy]
  | succ depth ih =>
    let H := 2^depth
    have hsize : 2^(depth+1) = H+H := by dsimp [H]; rw [pow_succ]; omega
    have hwhole : 0 ≤ energy x offset (depth+1) := energy_nonneg x offset (depth+1)
    have hleft : energy x offset depth ≤ energy x offset (depth+1) := by
      change energy x offset depth ≤ _ + energy x offset depth + energy x (offset+H) depth
      linarith [sq_nonneg (blockSum x offset (2^(depth+1))), energy_nonneg x (offset+H) depth]
    simp only [Nat.cast_add, Nat.cast_one]
    by_cases hsmall : k ≤ H
    · calc
        _ ≤ ((depth : ℝ)+1) * energy x offset depth := ih offset k hsmall
        _ ≤ ((depth : ℝ)+1) * energy x offset (depth+1) :=
          mul_le_mul_of_nonneg_left hleft (by positivity)
        _ ≤ _ := by nlinarith
    · have htail : k-H ≤ H := by omega
      have hr := ih (offset+H) (k-H) htail
      have hl := root_le_energy x offset depth
      have hp := weighted_square ((depth : ℝ)+1) (blockSum x offset H)
        (blockSum x (offset+H) (k-H)) (energy x offset depth) (energy x (offset+H) depth)
        (by positivity) hl hr
      have henergy : energy x offset depth + energy x (offset+H) depth ≤
          energy x offset (depth+1) := by
        change _ ≤ _ + energy x offset depth + energy x (offset+H) depth
        linarith [sq_nonneg (blockSum x offset (2^(depth+1)))]
      have hk' : k = H+(k-H) := by omega
      rw [hk', blockSum_add]
      exact hp.trans (mul_le_mul_of_nonneg_left henergy (by positivity))

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Nat → Ω → ℝ}

/-- Square-integrable orthogonal random variables. Centered, pairwise
uncorrelated variables satisfy this contract. No filtration is required. -/
structure Orthogonal (X : Nat → Ω → ℝ) (μ : Measure Ω) : Prop where
  square_integrable : ∀ i, MemLp (X i) 2 μ
  cross_zero : ∀ i j, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) = 0

theorem block_memLp (hX : ∀ i, MemLp (X i) 2 μ) (offset length : Nat) :
    MemLp (fun ω => blockSum (fun i => X i ω) offset length) 2 μ :=
  memLp_finsetSum _ (fun i _ => hX (offset+i))

theorem block_second_moment (hX : Orthogonal X μ) (offset length : Nat) :
    (∫ ω, (blockSum (fun i => X i ω) offset length)^2 ∂μ) =
      blockSum (fun i => ∫ ω, (X i ω)^2 ∂μ) offset length := by
  have hexp (ω : Ω) : (blockSum (fun i => X i ω) offset length)^2 =
      ∑ i ∈ Finset.range length, ∑ j ∈ Finset.range length, X (offset+i) ω * X (offset+j) ω := by
    simp only [blockSum, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hexp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · rw [Finset.sum_eq_single i]
      · simp only [pow_two]
      · intro j _ hji
        exact hX.cross_zero (offset+i) (offset+j) (by omega)
      · intro hn
        exact False.elim (hn hi)
    · intro j _
      exact (hX.square_integrable _).integrable_mul (hX.square_integrable _)
  · intro i _
    exact integrable_finsetSum _ (fun j _ =>
      (hX.square_integrable (offset+i)).integrable_mul (hX.square_integrable (offset+j)))

theorem energy_integrable (hX : ∀ i, MemLp (X i) 2 μ) (offset depth : Nat) :
    Integrable (fun ω => energy (fun i => X i ω) offset depth) μ := by
  induction depth generalizing offset with
  | zero => exact (block_memLp hX offset 1).integrable_sq
  | succ depth ih =>
    exact ((block_memLp hX offset (2^(depth+1))).integrable_sq.add (ih offset)).add (ih _)

/-- Each level contributes the same total second moment. This equality is the
step that converts the deterministic tree argument into a maximal inequality. -/
theorem energy_integral (hX : Orthogonal X μ) (offset depth : Nat) :
    (∫ ω, energy (fun i => X i ω) offset depth ∂μ) =
      ((depth : ℝ)+1) * blockSum (fun i => ∫ ω, (X i ω)^2 ∂μ) offset (2^depth) := by
  induction depth generalizing offset with
  | zero => simpa [energy] using block_second_moment hX offset 1
  | succ depth ih =>
    change (∫ ω, (blockSum (fun i => X i ω) offset (2^(depth+1)))^2 +
      energy (fun i => X i ω) offset depth + energy (fun i => X i ω) (offset+2^depth) depth ∂μ) = _
    have hroot := (block_memLp hX.square_integrable offset (2^(depth+1))).integrable_sq
    have hleft := energy_integrable hX.square_integrable offset depth
    have hright := energy_integrable hX.square_integrable (offset+2^depth) depth
    have hsplit := integral_add (hroot.add hleft) hright
    simp only [Pi.add_apply] at hsplit
    rw [integral_add hroot hleft] at hsplit
    rw [hsplit, block_second_moment hX, ih, ih]
    have hsize : 2^(depth+1) = 2^depth+2^depth := by rw [pow_succ]; omega
    rw [hsize, blockSum_add]
    push_cast
    ring

/-- Rademacher–Menshov with explicit constants on a dyadic horizon. This
finite-measure statement also applies to orthogonal functions outside a
probability space. Under a probability law it is a maximal tail bound. -/
theorem maximal_tail [IsFiniteMeasure μ] (hX : Orthogonal X μ) (depth : Nat)
    (t : ℝ) (ht : 0 < t) :
    μ.real {ω | ∃ k : Nat, k ≤ 2^depth ∧ t ≤ |blockSum (fun i => X i ω) 0 k|} ≤
      ((depth : ℝ)+1)^2 * blockSum (fun i => ∫ ω, (X i ω)^2 ∂μ) 0 (2^depth) / t^2 := by
  let scaled (ω : Ω) := ((depth : ℝ)+1) * energy (fun i => X i ω) 0 depth
  have hs : 0 ≤ᵐ[μ] scaled := ae_of_all _ (fun ω => mul_nonneg (by positivity)
    (energy_nonneg (fun i => X i ω) 0 depth))
  have hi : Integrable scaled μ := (energy_integrable hX.square_integrable 0 depth).const_mul _
  have hmark := mul_meas_ge_le_integral_of_nonneg hs hi (t^2)
  have hsub : {ω | ∃ k : Nat, k ≤ 2^depth ∧ t ≤ |blockSum (fun i => X i ω) 0 k|} ⊆
      {ω | t^2 ≤ scaled ω} := by
    rintro ω ⟨k, hk, ht'⟩
    have hp := prefix_sq_le (fun i => X i ω) 0 depth k hk
    have hsq : t^2 ≤ (blockSum (fun i => X i ω) 0 k)^2 := by
      nlinarith [sq_abs (blockSum (fun i => X i ω) 0 k)]
    exact hsq.trans hp
  have hmono := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (sq_nonneg t)
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [mul_comm]
  apply hmono.trans
  simpa only [scaled, integral_const_mul, energy_integral hX, pow_two, mul_assoc] using hmark

end Probability

end Stochastic.RademacherMenshov
