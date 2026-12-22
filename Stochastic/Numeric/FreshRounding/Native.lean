-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.FreshRounding
public import Stochastic.IID
@[expose] public section

namespace Stochastic.FreshRounding
open FloatLib.Floats.Formats.BinaryInterchange

/-- Direct execution consumes the tickets in chronological order. The next
state uses the actual native Float produced by the checked rounding cell. -/
def Plan.run {State : Type} (plan : Plan State) :
    (n : Nat) → State → (Fin n → Fin BinaryGenerator.cardinal) → Result State
  | 0, initial, _ => ⟨initial, 0, 0⟩
  | n + 1, initial, source =>
      prepend (plan.cell initial) (source 0)
        (plan.run n (plan.update initial ((plan.cell initial).runtime (source 0))) (Fin.tail source))

theorem Plan.run_program {State : Type} (plan : Plan State) (n : Nat) (initial : State) :
    (Program.iid n BinaryMoments.wordProgram).map (plan.run n initial) = plan.program n initial := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih =>
    rw [Program.iid, Program.map_bind, Plan.program]
    apply congrArg BinaryMoments.wordProgram.bind
    funext word
    rw [Program.map_comp]
    change (Program.iid n BinaryMoments.wordProgram).map
      (prepend (plan.cell initial) word ∘
        plan.run n (plan.update initial ((plan.cell initial).runtime word))) = _
    rw [← Program.map_comp, ih]

theorem Plan.run_centered_mse {State : Type} (plan : Plan State) (G : ℝ) (nonnegative : 0 ≤ G)
    (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G) (n : Nat) (initial : State) :
    (Program.iid n BinaryMoments.wordProgram).expect
      (fun source => (plan.run n initial source).centered^2) ≤ (n : ℝ) * G^2 := by
  have bound := plan.centered_mse G nonnegative gap n initial
  rw [← plan.run_program, Program.expect_map] at bound
  exact bound

/-- The bias is not discarded. Every executed trace has this explicit
deterministic bound, including traces with adaptive rounding inputs. -/
theorem Plan.run_bias_bound {State : Type} (plan : Plan State) (G : ℝ)
    (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G) (n : Nat) (initial : State)
    (source : Fin n → Fin BinaryGenerator.cardinal) :
    |((plan.run n initial source).bias : ℝ)| ≤
      (n : ℝ) * G / (BinaryGenerator.cardinal : ℝ) := by
  induction n generalizing initial with
  | zero => simp [Plan.run]
  | succ n ih =>
    change |(((plan.cell initial).drift +
      (plan.run n (plan.update initial ((plan.cell initial).runtime (source 0)))
        (Fin.tail source)).bias : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_add]
    have oneStep := ((plan.cell initial).drift_bound).trans
      (div_le_div_of_nonneg_right (gap initial) (Nat.cast_nonneg BinaryGenerator.cardinal))
    calc
      _ ≤ |((plan.cell initial).drift : ℝ)| +
          |((plan.run n (plan.update initial ((plan.cell initial).runtime (source 0)))
            (Fin.tail source)).bias : ℝ)| := abs_add_le _ _
      _ ≤ G / (BinaryGenerator.cardinal : ℝ) +
          (n : ℝ) * G / (BinaryGenerator.cardinal : ℝ) :=
        add_le_add oneStep (ih _ (Fin.tail source))
      _ = _ := by push_cast; ring

/-- A tail bound for the actual accumulated rounding error. The threshold
includes the finite 32-bit bias budget; it is not an unbiased idealization. -/
theorem Plan.run_error_probability {State : Type} (plan : Plan State) (G : ℝ)
    (nonnegative : 0 ≤ G) (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G)
    (n : Nat) (initial : State) (t : ℝ) (positive : 0 < t) :
    (Program.iid n BinaryMoments.wordProgram).law.toMeasure.real
      {source | t + (n : ℝ) * G / (BinaryGenerator.cardinal : ℝ) ≤
        |((plan.run n initial source).total : ℝ)|} ≤ (n : ℝ) * G^2 / t^2 := by
  have subset : {source | t + (n : ℝ) * G / (BinaryGenerator.cardinal : ℝ) ≤
        |((plan.run n initial source).total : ℝ)|} ⊆
      {source | t ≤ |(plan.run n initial source).centered|} := by
    intro source accepted
    have identity : ((plan.run n initial source).total : ℝ) =
        (plan.run n initial source).centered + ((plan.run n initial source).bias : ℝ) := by
      simp only [Result.centered, Rat.cast_sub]
      ring
    have triangle := abs_add_le (plan.run n initial source).centered
      ((plan.run n initial source).bias : ℝ)
    rw [← identity] at triangle
    have bias := plan.run_bias_bound G gap n initial source
    change t ≤ |(plan.run n initial source).centered|
    change t + (n : ℝ) * G / (BinaryGenerator.cardinal : ℝ) ≤ _ at accepted
    linarith
  have tail := FiniteMomentTail.absolute_probability (Program.iid n BinaryMoments.wordProgram)
    (fun source => (plan.run n initial source).centered)
    (measurable_of_countable _) 1 t positive
  have mse := plan.run_centered_mse G nonnegative gap n initial
  have reduced := tail.trans (div_le_div_of_nonneg_right mse (sq_nonneg t))
  exact (MeasureTheory.measureReal_mono subset).trans reduced

end Stochastic.FreshRounding
