-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Optimization.BFloat16.Circuit
public import Stochastic.Randomness.ChaCha20.OSSource
@[expose] public section

namespace Stochastic.BFloat16Quadratic
open MeasureTheory

theorem Circuit.failure_iff (m : Fin 33) (state : State) :
    Circuit.failure m state = true ↔ (m.val : ℝ) / 128 ≤ |error state| := by
  have bound : m.val ≤ 32 := Nat.le_of_lt_succ m.isLt
  have castLower : ((32 - m.val : Nat) : ℝ) = 32 - (m.val : ℝ) := by
    rw [Nat.cast_sub bound]
    norm_num
  have exactError : error state = ((state.val : ℝ) - 32) / 128 := by
    norm_num [error, value]
    ring
  rw [exactError, le_abs]
  simp only [Circuit.failure, decide_eq_true_eq]
  constructor
  · rintro (lower | upper)
    · have converted : (state.val : ℝ) ≤ ((32 - m.val : Nat) : ℝ) := by exact_mod_cast lower
      rw [castLower] at converted
      right
      linarith
    · have converted : (32 : ℝ) + (m.val : ℝ) ≤ (state.val : ℝ) := by exact_mod_cast upper
      left
      linarith
  · rintro (upper | lower)
    · right
      have converted : (32 : ℝ) + (m.val : ℝ) ≤ (state.val : ℝ) := by linarith
      exact_mod_cast converted
    · left
      have converted : (state.val : ℝ) ≤ ((32 - m.val : Nat) : ℝ) := by rw [castLower]; linarith
      exact_mod_cast converted

/-- The native failure event has the MSE tail bound under the complete IID
word law. The threshold comparison is exactly the closed machine program. -/
theorem ideal_failure_bound (n : Nat) (initial : State) (m : Fin 33) (positive : 0 < m.val) :
    (((EntropyVector.seedProgram n).law.map
      (fun source => Circuit.failure m (wordRun n initial source))) true).toReal ≤
      ((1 / 4 : ℝ)^n * error initial^2 + (1 - (1 / 4 : ℝ)^n) * (1025 / 49152)) /
        ((m.val : ℝ) / 128)^2 := by
  have mapped : (EntropyVector.seedProgram n).law.map
      (fun source => Circuit.failure m (wordRun n initial source)) =
      (program n initial).law.map (Circuit.failure m) := by
    change (EntropyVector.seedProgram n).law.map (Circuit.failure m ∘ wordRun n initial) = _
    rw [← PMF.map_comp, wordRun_law]
  rw [mapped, ← PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
    ← PMF.toMeasure_map _ _ (measurable_of_finite _),
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton true)]
  have threshold : 0 < (m.val : ℝ) / 128 := by positivity
  have tail := error_probability n initial ((m.val : ℝ) / 128) threshold
  simpa only [Measure.real, Set.preimage, Set.mem_singleton_iff, Circuit.failure_iff] using tail

/-- A computational guarantee for the concrete ChaCha20-seeded bfloat16
algorithm. The closed failure test and its exact linear cost are proved, so
the caller supplies only the named bounded cryptographic security assumption. -/
theorem chacha_failure_bound (n : Nat) (initial : State) (m : Fin 33) (positive : 0 < m.val)
    (fits : (n + 7) / 8 ≤ 2^32) (advantage : ℝ)
    (secure : ChaCha20.Secure n fits (120 * n + 118) advantage) :
    (((ChaCha20.law n fits).map
      (fun source => Circuit.failure m (wordRun n initial source))) true).toReal ≤
      ((1 / 4 : ℝ)^n * error initial^2 + (1 - (1 / 4 : ℝ)^n) * (1025 / 49152)) /
        ((m.val : ℝ) / 128)^2 + advantage :=
  ChaCha20.algorithm_bound fits (wordRun n initial) (Circuit.failure m)
    (Circuit.compile n initial m) (Circuit.compile_run n initial m)
    (120 * n + 118) advantage _ secure (le_of_eq (Circuit.compile_cost n initial m))
    (ideal_failure_bound n initial m positive)

/-- Native execution reads one checked 256-bit key and returns actual
bfloat16 bits. Oversized requests fail before the source is called. -/
def chachaRunBitsFromSource (reader : USize → IO ByteArray) (n : Nat) (initial : State) : IO UInt16 := do
  let words ← ChaCha20.fromSource reader n
  return wordRunBits n initial words

end Stochastic.BFloat16Quadratic
