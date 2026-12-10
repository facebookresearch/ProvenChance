-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Process
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

namespace Stochastic.Concentration

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Both tails are controlled, including the zero-variance case. -/
theorem subgaussian_absolute {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ {ω | ε ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * c))) := by
  have he : {ω | ε ≤ |X ω|} = {ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [← ofReal_measureReal, he]
  apply ENNReal.ofReal_le_ofReal
  calc
    μ.real ({ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω}) ≤
        μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * c)) + Real.exp (-ε ^ 2 / (2 * c)) :=
      add_le_add (hX.measure_ge_le hε) (hX.neg.measure_ge_le hε)
    _ = _ := by ring

/-- Adaptive increments use conditional moment bounds and the actual
filtration. Independence of the increments is not required. -/
theorem adaptive_absolute [StandardBorelSpace Ω]
    {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›} (hadapted : StronglyAdapted ℱ Y)
    (h0 : HasSubgaussianMGF (Y 0) (c 0) μ) (n : Nat)
    (hcond : ∀ i < n - 1,
      HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (c (i + 1)) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ {ω | ε ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, c i))) :=
  subgaussian_absolute
    (HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF hadapted h0 n hcond) hε

variable {α : Type*} [MeasurableSpace α]

theorem iid_centered_subgaussian (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    {c : ℝ≥0} (hX : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂p.measure) c p.measure)
    (n : Nat) : HasSubgaussianMGF (IIDProcess.centeredSum p f n) (n * c) (Tape.law p) := by
  unfold IIDProcess.centeredSum
  have hi := (Tape.independent p).comp
    (fun _ x => f x - ∫ y, f y ∂p.measure) (fun _ => hf.sub_const _)
  have hs (i : Nat) : HasSubgaussianMGF
      (fun tape : Nat → α => f (tape i) - ∫ y, f y ∂p.measure) c (Tape.law p) := by
    have hx : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂p.measure) c
        ((Tape.law p).map (fun tape => tape i)) := by rwa [Tape.coordinate_law]
    exact HasSubgaussianMGF.of_map (μ := Tape.law p) (Y := fun tape : Nat → α => tape i)
      (X := fun x => f x - ∫ y, f y ∂p.measure) (measurable_pi_apply i).aemeasurable hx
  simpa only [IIDProcess.centeredSum, Function.comp_def, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
    using HasSubgaussianMGF.sum_of_iIndepFun
    (c := fun _ : Nat => c) (s := Finset.range n) hi (fun i _ => hs i)

/-- Hoeffding's bound for the extracted IID tape. Finite data need only be
bounded; a Gaussian or another sub-Gaussian observation can use the previous
theorem directly. -/
theorem iid_bounded_absolute (p : Probability α) (f : α → ℝ) (hf : Measurable f)
    (a b : ℝ) (hbound : ∀ᵐ x ∂p.measure, f x ∈ Set.Icc a b)
    (n : Nat) {ε : ℝ} (hε : 0 ≤ ε) :
    (Tape.law p) {tape | ε ≤ |IIDProcess.centeredSum p f n tape|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * n * ((‖b-a‖₊ / 2) ^ 2)))) := by
  have hx := hasSubgaussianMGF_of_mem_Icc hf.aemeasurable hbound
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_ofNat, mul_assoc] using
    subgaussian_absolute (iid_centered_subgaussian p f hf hx n) hε

/-- A summable allocation of a total failure probability. Unlike a geometric
allocation at every time, this yields logarithmic time dependence in a
sub-Gaussian confidence radius. -/
noncomputable def budget (δ : ℝ) (n : Nat) : ℝ :=
  δ / (((n : ℝ) + 1) * ((n : ℝ) + 2))

theorem budget_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (n : Nat) : 0 ≤ budget δ n := by
  unfold budget
  positivity

theorem budget_sum (δ : ℝ) (N : Nat) :
    (∑ n ∈ Finset.range N, budget δ n) = δ - δ / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp [budget]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [budget, Nat.cast_add, Nat.cast_one]
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem budget_total {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑' n, ENNReal.ofReal (budget δ n)) ≤ ENNReal.ofReal δ := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => budget_nonneg hδ n), budget_sum]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ δ / ((N : ℝ) + 1) := by positivity
  linarith

omit [IsProbabilityMeasure μ] in
/-- Any proved per-time bounds give a simultaneous guarantee. The index may
then be selected adaptively, after observing the data. -/
theorem confidence_sequence (bad : Nat → Set Ω) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ n, μ (bad n) ≤ ENNReal.ofReal (budget δ n)) :
    μ (⋃ n, bad n) ≤ ENNReal.ofReal δ :=
  (measure_iUnion_le bad).trans ((tsum_le_tsum hbad).trans (budget_total hδ))

omit [IsProbabilityMeasure μ] in
theorem selected_time (bad : Nat → Set Ω) (time : Ω → Nat) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ n, μ (bad n) ≤ ENNReal.ofReal (budget δ n)) :
    μ {ω | ω ∈ bad (time ω)} ≤ ENNReal.ofReal δ := by
  apply (measure_mono ?_).trans (confidence_sequence bad hδ hbad)
  intro ω hω
  exact Set.mem_iUnion.mpr ⟨time ω, hω⟩

/-- An adaptive confidence sequence with user-chosen computable boundaries.
The exponential inequality is checked as a hypothesis, so underestimates
cannot be accepted as confidence radii. -/
theorem adaptive_confidence_sequence [StandardBorelSpace Ω]
    {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›} (hadapted : StronglyAdapted ℱ Y)
    (h0 : HasSubgaussianMGF (Y 0) (c 0) μ)
    (hcond : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) (c (i+1)) μ)
    (radius : Nat → ℝ) (hradius : ∀ n, 0 ≤ radius n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcalibration : ∀ n, 2 * Real.exp (-(radius n)^2 /
      (2 * ∑ i ∈ Finset.range (n+1), c i)) ≤ budget δ n) :
    μ (⋃ n, {ω | radius n ≤ |∑ i ∈ Finset.range (n+1), Y i ω|}) ≤
      ENNReal.ofReal δ := by
  apply confidence_sequence _ hδ
  intro n
  exact (adaptive_absolute hadapted h0 (n+1) (fun i _ => hcond i) (hradius n)).trans
    (ENNReal.ofReal_le_ofReal (hcalibration n))

noncomputable def boundary (variance : ℝ≥0) (δ : ℝ) (n : Nat) : ℝ :=
  Real.sqrt (2 * variance * Real.log (2 / budget δ n))

theorem boundary_nonneg (variance : ℝ≥0) (δ : ℝ) (n : Nat) :
    0 ≤ boundary variance δ n := Real.sqrt_nonneg _

/-- A concrete, nonvacuous calibration for positive variance and `0 < δ ≤ 1`.
Its radius grows as the square root of variance times logarithmic time. -/
theorem boundary_calibration (variance : ℝ≥0) (hv : 0 < variance)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : Nat) :
    2 * Real.exp (-(boundary variance δ n)^2 / (2 * variance)) = budget δ n := by
  have hb : 0 < budget δ n := by unfold budget; positivity
  have hb1 : budget δ n ≤ 1 := by
    unfold budget
    apply (div_le_one (by positivity)).mpr
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have harg : 0 < 2 / budget δ n := div_pos (by norm_num) hb
  have hlog : 0 ≤ Real.log (2 / budget δ n) := Real.log_nonneg (by
    apply (le_div_iff₀ hb).mpr
    linarith)
  have hsq : (boundary variance δ n)^2 = 2 * variance * Real.log (2 / budget δ n) :=
    Real.sq_sqrt (mul_nonneg (by positivity) hlog)
  rw [hsq]
  have hvR : (variance : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
  have he : -(2 * (variance : ℝ) * Real.log (2 / budget δ n)) / (2 * variance) =
      -Real.log (2 / budget δ n) := by field_simp
  rw [he, Real.exp_neg, Real.exp_log harg]
  field_simp

theorem adaptive_logarithmic_confidence [StandardBorelSpace Ω]
    {Y : Nat → Ω → ℝ} {c : Nat → ℝ≥0}
    {ℱ : Filtration Nat ‹MeasurableSpace Ω›} (hadapted : StronglyAdapted ℱ Y)
    (h0 : HasSubgaussianMGF (Y 0) (c 0) μ)
    (hcond : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) (c (i+1)) μ)
    (hv : ∀ n, 0 < ∑ i ∈ Finset.range (n+1), c i)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    μ (⋃ n, {ω | boundary (∑ i ∈ Finset.range (n+1), c i) δ n ≤
      |∑ i ∈ Finset.range (n+1), Y i ω|}) ≤ ENNReal.ofReal δ := by
  apply adaptive_confidence_sequence hadapted h0 hcond _
    (fun n => boundary_nonneg _ _ _) hδ.le
  intro n
  exact (boundary_calibration _ (hv n) δ hδ hδ1 n).le

end Stochastic.Concentration
