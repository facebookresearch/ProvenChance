-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.FiniteFejerFourier
@[expose] public section

namespace Stochastic.AffineQuadraticFejer
open ZMod
open scoped BigOperators
variable {p N : Nat} [NeZero p]

omit [NeZero p] in
theorem cast_difference_eq {n : Nat} (length : 2 * N ≤ p) (small : n < N) (j k : Fin N) :
    (j.val : ZMod p) - (k.val : ZMod p) = (n : ZMod p) ↔ j.val = k.val + n := by
  rw [sub_eq_iff_eq_add, add_comm (n : ZMod p) (k.val : ZMod p), ← Nat.cast_add]
  constructor
  · intro equal
    have values := congrArg ZMod.val equal
    have j_bound : j.val < p := by omega
    have sum_bound : k.val + n < p := by omega
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt j_bound, Nat.mod_eq_of_lt sum_bound] using values
  · intro equal
    rw [equal]

theorem finite_value_row (n : Nat) (k : Fin N) :
    (∑ j : Fin N, if j.val = k.val + n then (1 : Nat) else 0) =
      if k.val + n < N then 1 else 0 := by
  by_cases bound : k.val + n < N
  · let target : Fin N := ⟨k.val + n, bound⟩
    have same (j : Fin N) : j.val = k.val + n ↔ j = target := by
      change j.val = target.val ↔ j = target
      exact Fin.ext_iff.symm
    simp_rw [same]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_eq_left bound]
  · rw [ite_eq_right bound]
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    have j_bound := j.isLt
    omega

theorem finite_prefix_count (N d : Nat) (bound : d ≤ N) :
    (∑ k : Fin N, if k.val < d then (1 : Nat) else 0) = d := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < d then (1 : Nat) else 0) N,
    Finset.sum_boole]
  have filtered : (Finset.range N).filter (fun k => k < d) = Finset.range d := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [filtered, Finset.card_range]
  rfl

omit [NeZero p] in
/-- The triangular finite Fejér coefficient is exact when the interval and its
differences fit inside the cyclic group. -/
theorem frequency_count_nat {n : Nat} (length : 2 * N ≤ p) (small : n < N) :
    frequencyCount N (n : ZMod p) = N - n := by
  unfold frequencyCount
  simp_rw [cast_difference_eq length small]
  rw [Finset.sum_comm]
  simp_rw [finite_value_row]
  have split (k : Fin N) : (k.val + n < N) ↔ k.val < N - n := by omega
  simp_rw [split]
  exact finite_prefix_count N (N - n) (Nat.sub_le N n)

omit [NeZero p] in
theorem frequency_count_neg (t : ZMod p) : frequencyCount N (-t) = frequencyCount N t := by
  unfold frequencyCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have same : ((k.val : ZMod p) - (j.val : ZMod p) = -t) ↔
      (j.val : ZMod p) - (k.val : ZMod p) = t := by
    constructor <;> intro equal <;> linear_combination -equal
  simp only [same]

theorem kernel_fourier_nat {n : Nat} (positive : 0 < N) (length : 2 * N ≤ p) (small : n < N) :
    ZMod.dft (fun x => (kernel N x : ℂ)) (n : ZMod p) = ((N - n : Nat) : ℂ) / (N : ℂ) := by
  rw [kernel_fourier positive, frequency_count_nat length small]

end Stochastic.AffineQuadraticFejer
