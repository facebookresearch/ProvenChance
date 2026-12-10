-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.BinomialCDF

@[expose] public section

/-! Exact binomial tails with one rational normalization. The materialized
integer rows share the denominator `p.den ^ n`; their updates perform only
integer multiplication and addition. This avoids a gcd at every cell. -/

namespace Stochastic.BinomialCDF

def numeratorStep (a : Int) (b : Nat) (s : Nat) (values : Vector Int (s+1)) : Vector Int (s+1) :=
  Vector.ofFn fun i =>
    if i.val = 0 then ((b : Int)-a)*values[0]
    else ((b : Int)-a)*values[i.val] + a*values[i.val-1]'(by omega)

def numeratorRow : Nat → (s : Nat) → Int → Nat → Vector Int (s+1)
  | 0, s, _, _ => Vector.replicate (s+1) 1
  | n+1, s, a, b => numeratorStep a b s (numeratorRow n s a b)

theorem numerator_correct (n s : Nat) (p : ℚ) (i : Fin (s+1)) :
    (((numeratorRow n s p.num p.den)[i.val] : Int) : ℚ) =
      (p.den : ℚ)^n * recurrence n i.val p := by
  have hp : (p.num : ℚ) = p*(p.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast p.den_nz)).mp p.num_div_den
  induction n generalizing i with
  | zero => simp only [numeratorRow, Vector.getElem_replicate, Int.cast_one, pow_zero,
      recurrence, mul_one]
  | succ n ih =>
      rw [numeratorRow, numeratorStep, Vector.getElem_ofFn]
      change ((if i.val = 0 then ((p.den : Int)-p.num)*(numeratorRow n s p.num p.den)[0]
        else ((p.den : Int)-p.num)*(numeratorRow n s p.num p.den)[i.val] +
          p.num*(numeratorRow n s p.num p.den)[i.val-1]'(by omega) : Int) : ℚ) = _
      by_cases hi : i.val = 0
      · rw [ite_eq_left hi]
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        rw [ih ⟨0, by omega⟩, hp]
        simp only [hi, recurrence, pow_succ]
        ring
      · rw [ite_eq_right hi]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        rw [ih i, ih ⟨i.val-1, by omega⟩, hp]
        change ((p.den : ℚ)-p*p.den)*((p.den : ℚ)^n*recurrence n i.val p) +
          (p*p.den)*((p.den : ℚ)^n*recurrence n (i.val-1) p) =
          (p.den : ℚ)^(n+1)*recurrence (n+1) i.val p
        obtain ⟨j, he⟩ := Nat.exists_eq_succ_of_ne_zero hi
        rw [show i.val-1 = j by omega, he]
        change ((p.den : ℚ)-p*p.den)*((p.den : ℚ)^n*recurrence n (j+1) p) +
          (p*p.den)*((p.den : ℚ)^n*recurrence n j p) =
          (p.den : ℚ)^(n+1)*((1-p)*recurrence n (j+1) p+p*recurrence n j p)
        rw [pow_succ]
        ring

/-- Native exact evaluation: O(n(s+1)) integer operations, O(s+1) cells,
and one final rational division. The denominator is always nonzero. -/
def integerEvaluate (n s : Nat) (p : ℚ) : ℚ :=
  (((numeratorRow n s p.num p.den)[s] : Int) : ℚ) / (p.den^n : Nat)

theorem integerEvaluate_correct (n s : Nat) (p : ℚ) :
    integerEvaluate n s p = recurrence n s p := by
  unfold integerEvaluate
  rw [numerator_correct n s p ⟨s, by omega⟩, Nat.cast_pow]
  exact mul_div_cancel_left₀ _ (pow_ne_zero n (by exact_mod_cast p.den_nz))

theorem integerEvaluate_eq_evaluate (n s : Nat) (p : ℚ) :
    integerEvaluate n s p = evaluate n s p := by
  rw [integerEvaluate_correct, evaluate_correct]

end Stochastic.BinomialCDF
