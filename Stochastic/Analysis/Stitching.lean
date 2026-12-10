-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Exponential

@[expose] public section

namespace Stochastic.Concentration

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def epochLog (δ : ℝ) (k : Nat) : ℝ := Real.log (2 / budget δ k)

def epochScale (v₀ : ℝ) (k : Nat) : ℝ := v₀ * 2^k

/-- A conservative geometric-epoch boundary. Its variance clock is the
left endpoint of the epoch, and its error budget is spent over epochs. -/
noncomputable def epochBoundary (v₀ δ : ℝ) (k : Nat) : ℝ :=
  2 * epochScale v₀ k * Real.sqrt (epochLog δ k / epochScale v₀ k)

theorem budget_pos {δ : ℝ} (hδ : 0 < δ) (k : Nat) : 0 < budget δ k := by
  unfold budget
  positivity

theorem budget_le_one {δ : ℝ} (hδ : δ ≤ 1) (k : Nat) : budget δ k ≤ 1 := by
  unfold budget
  apply (div_le_one (by positivity)).mpr
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

theorem epochLog_pos {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : Nat) :
    0 < epochLog δ k := by
  apply Real.log_pos
  exact (lt_div_iff₀ (budget_pos hδ k)).mpr (by linarith [budget_le_one hδ1 k])

theorem epoch_calibration {δ : ℝ} (hδ : 0 < δ) (k : Nat) :
    2 * Real.exp (-epochLog δ k) = budget δ k := by
  unfold epochLog
  rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) (budget_pos hδ k))]
  have hb := (budget_pos hδ k).ne'
  field_simp

/-- The exact logarithmic penalty is in the epoch index. With `countEpoch`,
the sample count appears inside the logarithm twice. -/
theorem epochLog_expansion {δ : ℝ} (hδ : 0 < δ) (k : Nat) :
    epochLog δ k = Real.log (2/δ) + Real.log ((k : ℝ)+1) + Real.log ((k : ℝ)+2) := by
  have h1 : (k : ℝ)+1 ≠ 0 := by positivity
  have h2 : (k : ℝ)+2 ≠ 0 := by positivity
  have he : 2 / budget δ k = (2/δ) * (((k : ℝ)+1)*((k : ℝ)+2)) := by
    unfold budget
    field_simp
  unfold epochLog
  rw [he, Real.log_mul (div_ne_zero (by norm_num) hδ.ne') (mul_ne_zero h1 h2),
    Real.log_mul h1 h2]
  ring

theorem epochLog_upper {δ : ℝ} (hδ : 0 < δ) (k : Nat) :
    epochLog δ k ≤ Real.log (2/δ) + 2*Real.log ((k : ℝ)+2) := by
  rw [epochLog_expansion hδ k]
  have hlog := Real.log_le_log (by positivity : 0 < (k : ℝ)+1)
    (by linarith : (k : ℝ)+1 ≤ (k : ℝ)+2)
  linarith

theorem epochBoundary_nonneg {v₀ : ℝ} (hv : 0 ≤ v₀) (δ : ℝ) (k : Nat) :
    0 ≤ epochBoundary v₀ δ k := by
  unfold epochBoundary epochScale
  positivity

theorem epochBoundary_sq {v₀ δ : ℝ} (hv : 0 < v₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (k : Nat) : (epochBoundary v₀ δ k)^2 = 4 * epochScale v₀ k * epochLog δ k := by
  have he : 0 < epochScale v₀ k := by unfold epochScale; positivity
  unfold epochBoundary
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (epochLog_pos hδ hδ1 k).le he.le)]
  field_simp
  ring

/-- A maximal two-sided bound within one variance epoch. There is no union
over individual observation times inside the epoch. -/
theorem epoch_crossing {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›}
    (hZ : ∀ θ, Supermartingale (exponentialProcess Y c θ) ℱ μ)
    (hinit : ∀ θ, (∫ ω, exponentialProcess Y c θ 0 ω ∂μ) ≤ 1)
    {v₀ δ : ℝ} (hv : 0 < v₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : Nat) :
    μ {ω | ∃ n, varianceSum c n ∈ Set.Icc (epochScale v₀ k) (2 * epochScale v₀ k) ∧
      epochBoundary v₀ δ k ≤ |partialSum Y n ω|} ≤ ENNReal.ofReal (budget δ k) := by
  let v := epochScale v₀ k
  let a := epochLog δ k
  let θ := Real.sqrt (a/v)
  have hv' : 0 < v := by dsimp [v]; unfold epochScale; positivity
  have ha : 0 < a := epochLog_pos hδ hδ1 k
  have hθ : 0 ≤ θ := Real.sqrt_nonneg _
  have hsq : θ^2 * v = a := by
    dsimp [θ]
    rw [Real.sq_sqrt (div_nonneg ha.le hv'.le)]
    field_simp
  let bad (t : ℝ) : Set Ω :=
    {ω | ∃ n, a ≤ t * partialSum Y n ω - t^2 * varianceSum c n / 2}
  have hsub : {ω | ∃ n, varianceSum c n ∈ Set.Icc v (2*v) ∧
      epochBoundary v₀ δ k ≤ |partialSum Y n ω|} ⊆ bad θ ∪ bad (-θ) := by
    rintro ω ⟨n, hclock, hcross⟩
    have hvar := mul_le_mul_of_nonneg_left hclock.2 (sq_nonneg θ)
    have hr : epochBoundary v₀ δ k = 2*v*θ := rfl
    rcases le_abs.mp hcross with hpos | hneg
    · apply Or.inl
      refine ⟨n, ?_⟩
      rw [hr] at hpos
      have hm := mul_le_mul_of_nonneg_left hpos hθ
      nlinarith
    · apply Or.inr
      refine ⟨n, ?_⟩
      rw [hr] at hneg
      have hm := mul_le_mul_of_nonneg_left hneg hθ
      nlinarith
  apply (measure_mono hsub).trans
  apply (measure_union_le (bad θ) (bad (-θ))).trans
  have hplus := exponential_crossing θ a (hZ θ) (hinit θ)
  have hminus := exponential_crossing (-θ) a (hZ (-θ)) (hinit (-θ))
  apply (add_le_add hplus hminus).trans_eq
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  congr 1
  rw [← two_mul, epoch_calibration hδ k]

/-- Stitched confidence over the entire trajectory, with a deterministic
computable epoch selector. The clock bounds are checked arithmetic facts. -/
theorem stitched_confidence {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›}
    (hZ : ∀ θ, Supermartingale (exponentialProcess Y c θ) ℱ μ)
    (hinit : ∀ θ, (∫ ω, exponentialProcess Y c θ 0 ω ∂μ) ≤ 1)
    {v₀ δ : ℝ} (hv : 0 < v₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (epoch : Nat → Nat)
    (hclock : ∀ n, varianceSum c n ∈ Set.Icc (epochScale v₀ (epoch n))
      (2 * epochScale v₀ (epoch n))) :
    μ (⋃ n, {ω | epochBoundary v₀ δ (epoch n) ≤ |partialSum Y n ω|}) ≤
      ENNReal.ofReal δ := by
  let bad (k : Nat) : Set Ω := {ω | ∃ n,
    varianceSum c n ∈ Set.Icc (epochScale v₀ k) (2 * epochScale v₀ k) ∧
      epochBoundary v₀ δ k ≤ |partialSum Y n ω|}
  have hsub : (⋃ n, {ω | epochBoundary v₀ δ (epoch n) ≤ |partialSum Y n ω|}) ⊆
      ⋃ k, bad k := by
    intro ω hω
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
    exact Set.mem_iUnion.mpr ⟨epoch n, n, hclock n, hn⟩
  exact (measure_mono hsub).trans
    (confidence_sequence bad hδ.le (epoch_crossing hZ hinit hv hδ hδ1))

theorem adaptive_stitched [StandardBorelSpace Ω]
    {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›} (hY : StronglyAdapted ℱ Y)
    (h0 : HasSubgaussianMGF (Y 0) (c 0) μ)
    (hcond : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (Y (n+1)) (c (n+1)) μ)
    {v₀ δ : ℝ} (hv : 0 < v₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (epoch : Nat → Nat)
    (hclock : ∀ n, varianceSum c n ∈ Set.Icc (epochScale v₀ (epoch n))
      (2 * epochScale v₀ (epoch n))) :
    μ (⋃ n, {ω | epochBoundary v₀ δ (epoch n) ≤ |partialSum Y n ω|}) ≤
      ENNReal.ofReal δ :=
  stitched_confidence (subgaussian_exponential hY h0 hcond) (exponential_initial h0)
    hv hδ hδ1 epoch hclock

def countEpoch (n : Nat) : Nat := Nat.log2 (n+1)

theorem countEpoch_clock (c : ℝ≥0) (n : Nat) :
    varianceSum (fun _ => c) n ∈
      Set.Icc (epochScale c (countEpoch n)) (2 * epochScale c (countEpoch n)) := by
  have hl : (2 : ℝ)^(countEpoch n) ≤ (n+1 : Nat) := by
    exact_mod_cast Nat.log2_self_le (Nat.succ_ne_zero n)
  have hu : (n+1 : Nat) ≤ (2 : ℝ)^(countEpoch n + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := n+1)).le
  rw [pow_succ] at hu
  simp only [varianceSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    epochScale] at ⊢
  constructor
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_right hl c.coe_nonneg
  · nlinarith [mul_le_mul_of_nonneg_right hu c.coe_nonneg]

end Stochastic.Concentration
