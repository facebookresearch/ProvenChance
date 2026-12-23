-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.SeedCapacity
public import Stochastic.Randomness.Walsh.Joint
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

namespace Stochastic.SeedThreeCapacity
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The weighted Gram pairing is the expectation under the actual finite
program law. The argument permits a nonuniform law and unused seeds. -/
theorem gram_expect {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : Program Ω) (u v : Ω → ℝ) :
    SeedCapacity.gram (fun ω => p.law.toMeasure.real {ω}) u v =
      p.expect (fun ω => u ω * v ω) := by
  rw [Program.expect_eq_integral, integral_fintype (Program.integrable_law _ _)]
  simp only [SeedCapacity.gram, smul_eq_mul, mul_assoc]

/-- The `2n` observables used in the strength-three Rao bound. One product
is the constant observable because the anchor has square one. -/
noncomputable def vector {Ω ι : Type*} (X : ι → Ω → ℝ) (anchor : ι)
    (site : Bool × ι) (ω : Ω) : ℝ :=
  if site.1 then X anchor ω * X site.2 ω else X site.2 ω

variable {Ω ι : Type*} (p : Program Ω) (X : ι → Ω → ℝ)
  (moments : RademacherThree.Moments p X) (anchor : ι)
include moments anchor

theorem vector_unit (site : Bool × ι) (ω : Ω) :
    vector X anchor site ω * vector X anchor site ω = 1 := by
  rcases site with ⟨bit, i⟩
  cases bit
  · exact moments.unit i ω
  · change (X anchor ω * X i ω) * (X anchor ω * X i ω) = 1
    calc
      _ = (X anchor ω * X anchor ω) * (X i ω * X i ω) := by ring
      _ = 1 := by rw [moments.unit, moments.unit, mul_one]

theorem vector_pair (a b : Bool × ι) (different : a ≠ b) :
    p.expect (fun ω => vector X anchor a ω * vector X anchor b ω) = 0 := by
  rcases a with ⟨first, i⟩
  rcases b with ⟨second, j⟩
  cases first <;> cases second
  · exact moments.pair i j (fun equal => different (congrArg (fun t => (false, t)) equal))
  · change p.expect (fun ω => X i ω * (X anchor ω * X j ω)) = 0
    simpa only [mul_assoc] using moments.triple i anchor j
  · change p.expect (fun ω => (X anchor ω * X i ω) * X j ω) = 0
    exact moments.triple anchor i j
  · have cancellation (ω : Ω) :
        (X anchor ω * X i ω) * (X anchor ω * X j ω) = X i ω * X j ω := by
      calc
        _ = (X anchor ω * X anchor ω) * (X i ω * X j ω) := by ring
        _ = _ := by rw [moments.unit, one_mul]
    change p.expect (fun ω => (X anchor ω * X i ω) * (X anchor ω * X j ω)) = 0
    simp_rw [cancellation]
    exact moments.pair i j (fun equal => different (congrArg (fun t => (true, t)) equal))

/-- Classical strength-three Rao bound: a finite program producing `n`
three-wise independent Rademacher variables needs at least `2n` seeds.
This is a lower bound on sign-family seed spaces, not on all estimators. -/
theorem seed_card_bound [Fintype Ω] [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] : 2 * Fintype.card ι ≤ Fintype.card Ω := by
  have orthogonal : ∀ a b : Bool × ι, a ≠ b →
      SeedCapacity.gram (fun ω => p.law.toMeasure.real {ω})
        (vector X anchor a) (vector X anchor b) = 0 := by
    intro a b different
    rw [gram_expect]
    exact vector_pair p X moments anchor a b different
  have nondegenerate : ∀ a : Bool × ι,
      SeedCapacity.gram (fun ω => p.law.toMeasure.real {ω})
        (vector X anchor a) (vector X anchor a) ≠ 0 := by
    intro a
    rw [gram_expect]
    simp_rw [vector_unit p X moments anchor, Program.expect_const]
    exact one_ne_zero
  have bound := SeedCapacity.card_le_seed_card _ (vector X anchor) orthogonal nondegenerate
  simpa only [Fintype.card_prod, Fintype.card_bool] using bound

omit moments anchor

/-- With `2^k` outputs, at least `k+1` fair seed bits are necessary even
when the mapping from seed bits to the signs is arbitrary. -/
theorem seed_bits_bound (s k : Nat) (p : Program (Fin s → Bool))
    (X : WalshBlock.Bits k → (Fin s → Bool) → ℝ)
    (moments : RademacherThree.Moments p X) : k + 1 ≤ s := by
  have bound := seed_card_bound p X moments (fun _ => false)
  simp only [WalshBlock.Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at bound
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa only [pow_succ, Nat.mul_comm] using bound

/-- The executable common-sign Walsh construction attains the cardinality
lower bound for every `k`, including `k=0`. -/
theorem walsh_optimal (k : Nat) :
    Fintype.card (WalshBlock.Seed k) = 2 * Fintype.card (WalshBlock.Bits k) := by
  rw [WalshBlock.seed_card, WalshBlock.output_card, pow_succ, Nat.mul_comm]

end Stochastic.SeedThreeCapacity
