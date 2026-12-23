-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.FreshRounding.Precision
@[expose] public section

namespace Stochastic.FreshRounding
open FloatLib.Floats.Formats.BinaryInterchange

noncomputable def localCenteredBits (r : Nat) (cell : SRCell.Cell FloatFormat.binary64)
    (word : Fin (2^r)) : ℝ :=
  ((cell.valueBits r word - cell.input : ℚ) : ℝ) - (cell.driftBits r : ℝ)

theorem local_meanBits (r : Nat) (cell : SRCell.Cell FloatFormat.binary64) :
    (Program.uniform (2^r) (by positivity)).expect (localCenteredBits r cell) = 0 := by
  unfold localCenteredBits
  rw [Program.expect_sub, cell.mean_errorBits, Program.expect_const]
  ring

/-- The exact variance of the two-point, finite-bit rounding law. Its
probability is the executable truncated probability rather than the ideal
interpolation probability. -/
theorem local_mseBits_eq (r : Nat) (cell : SRCell.Cell FloatFormat.binary64) :
    (Program.uniform (2^r) (by positivity)).expect (fun word => localCenteredBits r cell word^2) =
      (cell.gap : ℝ)^2 * (cell.roundProbabilityBits r : ℝ) *
        (1 - (cell.roundProbabilityBits r : ℝ)) := by
  let lo : ℝ := SRCell.lowerValue FloatFormat.binary64 cell.input
  let hi : ℝ := SRCell.upperValue FloatFormat.binary64 cell.input
  let q : ℝ := cell.roundProbabilityBits r
  let mean : ℝ := lo + (hi-lo)*q
  have interpolation := congrArg (fun value : ℚ => (value : ℝ)) cell.valid.2.2.2
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at interpolation
  have centered (word : Fin (2^r)) :
      localCenteredBits r cell word = (cell.valueBits r word : ℝ) - mean := by
    dsimp [localCenteredBits, mean, lo, hi, q, SRCell.Cell.driftBits]
    simp only [Rat.cast_sub, Rat.cast_mul]
    linarith
  have squared (word : Fin (2^r)) :
      ((cell.valueBits r word : ℝ) - mean)^2 =
        (hi+lo-2*mean)*(cell.valueBits r word : ℝ) + mean^2 - hi*lo := by
    dsimp [SRCell.Cell.valueBits, lo, hi]
    split_ifs <;> ring
  calc
    _ = (hi+lo-2*mean)*mean + mean^2 - hi*lo := by
      simp_rw [centered, squared]
      rw [Program.expect_sub, Program.expect_add, Program.expect_mul,
        Program.expect_const, Program.expect_const, cell.valueBits_mean]
    _ = _ := by
      dsimp [mean, lo, hi, q]
      simp only [SRCell.Cell.gap, Rat.cast_abs, Rat.cast_sub, sq_abs]
      ring

/-- The sharp universal variance constant is one quarter of the squared
endpoint gap, for every bit width and every accepted signed binary64 cell. -/
theorem local_mseBits (r : Nat) (cell : SRCell.Cell FloatFormat.binary64) :
    (Program.uniform (2^r) (by positivity)).expect (fun word => localCenteredBits r cell word^2) ≤
      (cell.gap : ℝ)^2 / 4 := by
  rw [local_mseBits_eq]
  have fraction : (cell.roundProbabilityBits r : ℝ) *
      (1 - (cell.roundProbabilityBits r : ℝ)) ≤ 1/4 := by
    nlinarith [sq_nonneg ((cell.roundProbabilityBits r : ℝ) - 1/2)]
  calc
    _ = (cell.gap : ℝ)^2 * ((cell.roundProbabilityBits r : ℝ) *
        (1 - (cell.roundProbabilityBits r : ℝ))) := by ring
    _ ≤ (cell.gap : ℝ)^2 * (1/4) := mul_le_mul_of_nonneg_left fraction (sq_nonneg _)
    _ = _ := by ring

def prependBits (r : Nat) {State : Type} (cell : SRCell.Cell FloatFormat.binary64)
    (word : Fin (2^r)) (rest : Result State) : Result State :=
  { state := rest.state, total := cell.valueBits r word - cell.input + rest.total,
    bias := cell.driftBits r + rest.bias }

theorem prependBits_centered (r : Nat) {State : Type} (cell : SRCell.Cell FloatFormat.binary64)
    (word : Fin (2^r)) (rest : Result State) :
    (prependBits r cell word rest).centered = localCenteredBits r cell word + rest.centered := by
  simp only [prependBits, Result.centered, localCenteredBits, Rat.cast_sub, Rat.cast_add]
  ring

def Plan.bitsProgram {State : Type} (plan : Plan State) (r : Nat) :
    Nat → State → Program (Result State)
  | 0, state => .pure ⟨state, 0, 0⟩
  | n+1, state => (Program.uniform (2^r) (by positivity)).bind (fun word =>
      (plan.bitsProgram r n (plan.update state ((plan.cell state).runtimeBits r word))).map
        (prependBits r (plan.cell state) word))

theorem Plan.centered_meanBits {State : Type} (plan : Plan State) (r n : Nat) (initial : State) :
    (plan.bitsProgram r n initial).expect Result.centered = 0 := by
  induction n generalizing initial with
  | zero => simp [Plan.bitsProgram, Result.centered]
  | succ n ih =>
    rw [Plan.bitsProgram, Program.expect_bind]
    have internal (word : Fin (2^r)) :
        ((plan.bitsProgram r n (plan.update initial ((plan.cell initial).runtimeBits r word))).map
          (prependBits r (plan.cell initial) word)).expect Result.centered =
            localCenteredBits r (plan.cell initial) word := by
      rw [Program.expect_map]
      simp_rw [prependBits_centered]
      rw [Program.expect_add, Program.expect_const, ih, add_zero]
    simp_rw [internal]
    exact local_meanBits _ _

/-- Complete state-dependent execution has linear centered variance. The
freshness condition is implemented by a new uniform ticket at each bind. -/
theorem Plan.centered_mseBits {State : Type} (plan : Plan State) (r : Nat)
    (G : ℝ) (nonnegative : 0 ≤ G) (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G)
    (n : Nat) (initial : State) :
    (plan.bitsProgram r n initial).expect (fun result => result.centered^2) ≤
      (n : ℝ)*G^2/4 := by
  induction n generalizing initial with
  | zero => simp [Plan.bitsProgram, Result.centered]
  | succ n ih =>
    rw [Plan.bitsProgram, Program.expect_bind]
    have internal (word : Fin (2^r)) :
        ((plan.bitsProgram r n (plan.update initial ((plan.cell initial).runtimeBits r word))).map
          (prependBits r (plan.cell initial) word)).expect (fun result => result.centered^2) ≤
            localCenteredBits r (plan.cell initial) word^2 + (n : ℝ)*G^2/4 := by
      rw [Program.expect_map]
      have identity : (fun rest : Result State => (prependBits r (plan.cell initial) word rest).centered^2) =
          (fun rest : Result State => localCenteredBits r (plan.cell initial) word^2 +
            (2 * localCenteredBits r (plan.cell initial) word) * rest.centered + rest.centered^2) := by
        funext rest
        rw [prependBits_centered]
        ring
      rw [identity, Program.expect_add, Program.expect_add, Program.expect_const,
        Program.expect_mul, plan.centered_meanBits, mul_zero, add_zero]
      exact add_le_add (le_refl _) (ih _)
    have bound := (Program.uniform (2^r) (by positivity)).expect_mono internal
    rw [Program.expect_add, Program.expect_const] at bound
    have oneStep := local_mseBits r (plan.cell initial)
    have gapNonnegative : 0 ≤ ((plan.cell initial).gap : ℝ) := by
      exact_mod_cast (abs_nonneg _ : 0 ≤ (plan.cell initial).gap)
    have squared : ((plan.cell initial).gap : ℝ)^2 ≤ G^2 := by
      nlinarith [gap initial, nonnegative]
    have result := bound.trans (add_le_add
      (oneStep.trans (div_le_div_of_nonneg_right squared (by norm_num)))
      (le_refl ((n : ℝ)*G^2/4)))
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div, add_comm] using result

/-- The direct interpreter reads tickets chronologically and retains both
the actual rounding error and the actual state-dependent bias. -/
def Plan.runBits {State : Type} (plan : Plan State) (r : Nat) :
    (n : Nat) → State → (Fin n → Fin (2^r)) → Result State
  | 0, initial, _ => ⟨initial, 0, 0⟩
  | n+1, initial, source =>
      prependBits r (plan.cell initial) (source 0)
        (plan.runBits r n (plan.update initial ((plan.cell initial).runtimeBits r (source 0)))
          (Fin.tail source))

theorem Plan.runBits_program {State : Type} (plan : Plan State) (r n : Nat) (initial : State) :
    (Program.iid n (Program.uniform (2^r) (by positivity))).map (plan.runBits r n initial) =
      plan.bitsProgram r n initial := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih =>
    rw [Program.iid, Program.map_bind, Plan.bitsProgram]
    apply congrArg (Program.uniform (2^r) (by positivity)).bind
    funext word
    rw [Program.map_comp]
    change (Program.iid n (Program.uniform (2^r) (by positivity))).map
      (prependBits r (plan.cell initial) word ∘
        plan.runBits r n (plan.update initial ((plan.cell initial).runtimeBits r word))) = _
    rw [← Program.map_comp, ih]

theorem Plan.runBits_bias_bound {State : Type} (plan : Plan State) (r : Nat) (G : ℝ)
    (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G) (n : Nat) (initial : State)
    (source : Fin n → Fin (2^r)) :
    |((plan.runBits r n initial source).bias : ℝ)| ≤ (n : ℝ)*G/(2^r : ℝ) := by
  induction n generalizing initial with
  | zero => simp [Plan.runBits]
  | succ n ih =>
    change |(((plan.cell initial).driftBits r +
      (plan.runBits r n (plan.update initial ((plan.cell initial).runtimeBits r (source 0)))
        (Fin.tail source)).bias : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_add]
    have oneStep := ((plan.cell initial).driftBits_bound r).trans
      (div_le_div_of_nonneg_right (gap initial) (by positivity))
    calc
      _ ≤ |((plan.cell initial).driftBits r : ℝ)| +
          |((plan.runBits r n (plan.update initial ((plan.cell initial).runtimeBits r (source 0)))
            (Fin.tail source)).bias : ℝ)| := abs_add_le _ _
      _ ≤ G/(2^r : ℝ) + (n : ℝ)*G/(2^r : ℝ) :=
        add_le_add oneStep (ih _ (Fin.tail source))
      _ = _ := by push_cast; ring

theorem Plan.runBits_error_probability {State : Type} (plan : Plan State) (r : Nat) (G : ℝ)
    (nonnegative : 0 ≤ G) (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G)
    (n : Nat) (initial : State) (t : ℝ) (positive : 0 < t) :
    (Program.iid n (Program.uniform (2^r) (by positivity))).law.toMeasure.real
      {source | t + (n : ℝ)*G/(2^r : ℝ) ≤ |((plan.runBits r n initial source).total : ℝ)|} ≤
        (n : ℝ)*G^2/(4*t^2) := by
  have subset : {source | t + (n : ℝ)*G/(2^r : ℝ) ≤ |((plan.runBits r n initial source).total : ℝ)|} ⊆
      {source | t ≤ |(plan.runBits r n initial source).centered|} := by
    intro source accepted
    have identity : ((plan.runBits r n initial source).total : ℝ) =
        (plan.runBits r n initial source).centered + ((plan.runBits r n initial source).bias : ℝ) := by
      simp only [Result.centered, Rat.cast_sub]
      ring
    have triangle := abs_add_le (plan.runBits r n initial source).centered
      ((plan.runBits r n initial source).bias : ℝ)
    rw [← identity] at triangle
    have bias := plan.runBits_bias_bound r G gap n initial source
    change t ≤ |(plan.runBits r n initial source).centered|
    change t + (n : ℝ)*G/(2^r : ℝ) ≤ _ at accepted
    linarith
  have tail := FiniteMomentTail.absolute_probability
    (Program.iid n (Program.uniform (2^r) (by positivity)))
    (fun source => (plan.runBits r n initial source).centered)
    (measurable_of_countable _) 1 t positive
  have mse := plan.centered_mseBits r G nonnegative gap n initial
  rw [← plan.runBits_program, Program.expect_map] at mse
  have reduced := tail.trans (div_le_div_of_nonneg_right mse (sq_nonneg t))
  have inclusion := (MeasureTheory.measureReal_mono subset).trans reduced
  convert inclusion using 1
  ring

theorem prependBits_32 {State : Type} (cell : SRCell.Cell FloatFormat.binary64)
    (word : Fin BinaryGenerator.cardinal) (rest : Result State) :
    prependBits 32 cell word rest = prepend cell word rest := rfl

theorem Plan.runBits_32 {State : Type} (plan : Plan State) (n : Nat) (initial : State)
    (source : Fin n → Fin BinaryGenerator.cardinal) :
    plan.runBits 32 n initial source = plan.run n initial source := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih =>
    rw [Plan.runBits, Plan.run, SRCell.Cell.runtimeBits_32, prependBits_32, ih]

end Stochastic.FreshRounding
