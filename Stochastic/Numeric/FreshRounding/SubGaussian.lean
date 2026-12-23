-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.FreshRounding.WordSource
public import Mathlib.Probability.Moments.SubGaussian
@[expose] public section

namespace Stochastic.FreshRounding
open MeasureTheory ProbabilityTheory
open FloatLib.Floats.Formats.BinaryInterchange

/-- Hoeffding's envelope uses the endpoint gap, rather than twice an
absolute error bound. The observable is centered by the actual finite-bit
bias; it is not assumed that finite-bit rounding is unbiased. -/
theorem local_mgfBits (r : Nat) (cell : SRCell.Cell FloatFormat.binary64) (θ : ℝ) :
    (Program.uniform (2^r) (by positivity)).expect
      (fun word => Real.exp (θ * localCenteredBits r cell word)) ≤
        Real.exp ((cell.gap : ℝ)^2 * θ^2 / 8) := by
  let lo : ℝ := SRCell.lowerValue FloatFormat.binary64 cell.input
  let hi : ℝ := SRCell.upperValue FloatFormat.binary64 cell.input
  let shift : ℝ := (cell.input : ℝ) + (cell.driftBits r : ℝ)
  let a : ℝ := min lo hi - shift
  let b : ℝ := max lo hi - shift
  have bounded (word : Fin (2^r)) : localCenteredBits r cell word ∈ Set.Icc a b := by
    dsimp [localCenteredBits, SRCell.Cell.valueBits]
    split_ifs
    · simp only [Rat.cast_sub]
      dsimp [a, b, shift, lo, hi]
      constructor <;> linarith [min_le_right
        (SRCell.lowerValue FloatFormat.binary64 cell.input : ℝ)
        (SRCell.upperValue FloatFormat.binary64 cell.input : ℝ),
        le_max_right (SRCell.lowerValue FloatFormat.binary64 cell.input : ℝ)
          (SRCell.upperValue FloatFormat.binary64 cell.input : ℝ)]
    · simp only [Rat.cast_sub]
      dsimp [a, b, shift, lo, hi]
      constructor <;> linarith [min_le_left
        (SRCell.lowerValue FloatFormat.binary64 cell.input : ℝ)
        (SRCell.upperValue FloatFormat.binary64 cell.input : ℝ),
        le_max_left (SRCell.lowerValue FloatFormat.binary64 cell.input : ℝ)
          (SRCell.upperValue FloatFormat.binary64 cell.input : ℝ)]
  have mean : ∫ word, localCenteredBits r cell word
      ∂(Program.uniform (2^r) (by positivity)).law.toMeasure = 0 := by
    rw [← Program.expect_eq_integral]
    exact local_meanBits r cell
  have subgaussian := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable (localCenteredBits r cell)).aemeasurable
    (ae_of_all _ bounded) mean
  have width : b-a = |hi-lo| := by
    calc
      b-a = max lo hi-min lo hi := by dsimp [a, b]; ring
      _ = |hi-lo| := by rw [max_sub_min_eq_abs, abs_sub_comm]
  have exponent : (((‖b-a‖₊ / 2 : NNReal)^2 : NNReal) : ℝ) * θ^2 / 2 =
      (cell.gap : ℝ)^2 * θ^2 / 8 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, width, abs_abs]
    dsimp [SRCell.Cell.gap, lo, hi]
    push_cast
    ring
  have bound := subgaussian.mgf_le θ
  rw [exponent] at bound
  simpa only [mgf, Program.expect_eq_integral] using bound

/-- The adaptive continuation may depend on every previous rounded Float.
The next uniform ticket is introduced by the program's bind at each step. -/
theorem Plan.centered_mgfBits {State : Type} (plan : Plan State) (r : Nat)
    (G : ℝ) (nonnegative : 0 ≤ G) (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G)
    (n : Nat) (initial : State) (θ : ℝ) :
    (plan.bitsProgram r n initial).expect (fun result => Real.exp (θ * result.centered)) ≤
      Real.exp ((n : ℝ)*G^2*θ^2/8) := by
  induction n generalizing initial with
  | zero => simp [Plan.bitsProgram, Result.centered]
  | succ n ih =>
    rw [Plan.bitsProgram, Program.expect_bind]
    have internal (word : Fin (2^r)) :
        ((plan.bitsProgram r n (plan.update initial ((plan.cell initial).runtimeBits r word))).map
          (prependBits r (plan.cell initial) word)).expect
            (fun result => Real.exp (θ * result.centered)) ≤
              Real.exp (θ * localCenteredBits r (plan.cell initial) word) *
                Real.exp ((n : ℝ)*G^2*θ^2/8) := by
      rw [Program.expect_map]
      simp_rw [prependBits_centered, mul_add, Real.exp_add]
      rw [Program.expect_mul]
      exact mul_le_mul_of_nonneg_left (ih _) (Real.exp_nonneg _)
    have bound := (Program.uniform (2^r) (by positivity)).expect_mono internal
    have commute : (fun word : Fin (2^r) =>
        Real.exp (θ * localCenteredBits r (plan.cell initial) word) *
          Real.exp ((n : ℝ)*G^2*θ^2/8)) =
        (fun word => Real.exp ((n : ℝ)*G^2*θ^2/8) *
          Real.exp (θ * localCenteredBits r (plan.cell initial) word)) := by
      funext word
      exact mul_comm _ _
    rw [commute, Program.expect_mul] at bound
    have gapNonnegative : 0 ≤ ((plan.cell initial).gap : ℝ) := by
      exact_mod_cast (abs_nonneg _ : 0 ≤ (plan.cell initial).gap)
    have squared : ((plan.cell initial).gap : ℝ)^2 ≤ G^2 := by
      nlinarith [gap initial, nonnegative]
    have oneStep := (local_mgfBits r (plan.cell initial) θ).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right squared (sq_nonneg θ)) (by norm_num)))
    calc
      _ ≤ Real.exp ((n : ℝ)*G^2*θ^2/8) * Real.exp (G^2*θ^2/8) :=
        bound.trans (mul_le_mul_of_nonneg_left oneStep (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

theorem Plan.runBits_subgaussian {State : Type} (plan : Plan State) (r : Nat)
    (G : ℝ) (nonnegative : 0 ≤ G) (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G)
    (n : Nat) (initial : State) :
    HasSubgaussianMGF (fun source => (plan.runBits r n initial source).centered)
      ⟨(n : ℝ)*G^2/4, by positivity⟩
      (Program.iid n (Program.uniform (2^r) (by positivity))).law.toMeasure where
  integrable_exp_mul _ := Program.integrable_law _ _
  mgf_le θ := by
    rw [mgf, ← Program.expect_eq_integral]
    have bound := plan.centered_mgfBits r G nonnegative gap n initial θ
    rw [← plan.runBits_program, Program.expect_map] at bound
    convert bound using 1
    congr 1
    change ((n : ℝ)*G^2/4)*θ^2/2 = (n : ℝ)*G^2*θ^2/8
    ring

/-- A two-sided exponential bound for the executed rounding error. The
finite-bit bias budget is retained in the threshold, including adaptive
inputs and signed or subnormal rounding cells. -/
theorem Plan.runBits_error_exponential {State : Type} (plan : Plan State) (r : Nat)
    (G : ℝ) (positiveGap : 0 < G) (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G)
    (n : Nat) (positiveSteps : 0 < n) (initial : State) (t : ℝ) (positive : 0 < t) :
    (Program.iid n (Program.uniform (2^r) (by positivity))).law.toMeasure.real
      {source | t + (n : ℝ)*G/(2^r : ℝ) ≤ |((plan.runBits r n initial source).total : ℝ)|} ≤
        2*Real.exp (-2*t^2/((n : ℝ)*G^2)) := by
  let X := fun source => (plan.runBits r n initial source).centered
  have subgaussian := plan.runBits_subgaussian r G positiveGap.le gap n initial
  have upper := subgaussian.measure_ge_le positive.le
  have lower := subgaussian.neg.measure_ge_le positive.le
  have inclusion : {source | t + (n : ℝ)*G/(2^r : ℝ) ≤
        |((plan.runBits r n initial source).total : ℝ)|} ⊆
      {source | t ≤ X source} ∪ {source | t ≤ -X source} := by
    intro source accepted
    have identity : ((plan.runBits r n initial source).total : ℝ) =
        X source + ((plan.runBits r n initial source).bias : ℝ) := by
      dsimp [X, Result.centered]
      push_cast
      ring
    have triangle := abs_add_le (X source) ((plan.runBits r n initial source).bias : ℝ)
    rw [← identity] at triangle
    have bias := plan.runBits_bias_bound r G gap n initial source
    change t + (n : ℝ)*G/(2^r : ℝ) ≤
      |((plan.runBits r n initial source).total : ℝ)| at accepted
    have centered : t ≤ |X source| := by linarith
    exact le_abs.mp centered
  have summed := (measureReal_mono
    (μ := (Program.iid n (Program.uniform (2^r) (by positivity))).law.toMeasure)
    inclusion).trans (measureReal_union_le _ _)
  have exponent : -t^2 / (2*((n : ℝ)*G^2/4)) = -2*t^2/((n : ℝ)*G^2) := by
    have nPositive : (0 : ℝ) < n := by exact_mod_cast positiveSteps
    field_simp [nPositive.ne', positiveGap.ne']
    ring
  change (Program.iid n (Program.uniform (2^r) (by positivity))).law.toMeasure.real
    {source | t ≤ (plan.runBits r n initial source).centered} ≤
      Real.exp (-t^2/(2*((n : ℝ)*G^2/4))) at upper
  change (Program.iid n (Program.uniform (2^r) (by positivity))).law.toMeasure.real
    {source | t ≤ -(plan.runBits r n initial source).centered} ≤
      Real.exp (-t^2/(2*((n : ℝ)*G^2/4))) at lower
  rw [exponent] at upper lower
  dsimp only [X] at summed
  linarith

/-- The same bound is for the actual one-machine-word-per-operation
interpreter. It assumes the joint IID reference word law explicitly. -/
theorem Plan.runWords_error_exponential {State : Type} (plan : Plan State)
    (r : Nat) (width : r ≤ 64) (G : ℝ) (positiveGap : 0 < G)
    (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G) (n : Nat) (positiveSteps : 0 < n)
    (initial : State) (t : ℝ) (positive : 0 < t) :
    (EntropyVector.seedProgram n).law.toMeasure.real
      {source | t + (n : ℝ)*G/(2^r : ℝ) ≤ |((plan.runWords r width n initial source).total : ℝ)|} ≤
        2*Real.exp (-2*t^2/((n : ℝ)*G^2)) := by
  let : Countable UInt64 := word_countable
  have bound := plan.runBits_error_exponential r G positiveGap gap n positiveSteps initial t positive
  have mapped := congrArg (fun law : PMF (Fin n → Fin (2^r)) =>
      law.toMeasure.real {source | t + (n : ℝ)*G/(2^r : ℝ) ≤
        |((plan.runBits r n initial source).total : ℝ)|}) (wordTickets_law r width n)
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    MeasureTheory.Measure.real, MeasureTheory.Measure.map_apply (measurable_of_countable _)
      (Set.to_countable _).measurableSet] at mapped
  simpa only [Plan.runWords, Set.preimage, Set.mem_ofPred_eq, MeasureTheory.Measure.real]
    using mapped.le.trans bound

end Stochastic.FreshRounding
