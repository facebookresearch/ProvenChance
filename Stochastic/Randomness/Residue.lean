-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Analysis.Mean

@[expose] public section

namespace Stochastic.Residue

open scoped BigOperators

/-- A total data-row mapping. No rejection draws or retry law are involved. -/
def row (m : Nat) (hm : 0 < m) (i : Nat) : Fin m := ⟨i % m, Nat.mod_lt i hm⟩

def expand {α : Type*} {m : Nat} (hm : 0 < m) (data : Fin m → α) {p : Nat}
    (i : Fin p) : α := data (row m hm i.val)

theorem periodic_shift {R : Type*} (m : Nat) (f : Nat → R)
    (hf : ∀ i, f (m + i) = f i) (q i : Nat) : f (q * m + i) = f i := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, show q * m + m + i = m + (q * m + i) by omega, hf, ih]

theorem sum_periodic_blocks {R : Type*} [AddCommMonoid R] (m : Nat) (f : Nat → R)
    (hf : ∀ i, f (m + i) = f i) (q : Nat) :
    (∑ i ∈ Finset.range (q * m), f i) = q • ∑ i ∈ Finset.range m, f i := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp_rw [periodic_shift m f hf q]
      rw [succ_nsmul]

theorem sum_periodic {R : Type*} [AddCommMonoid R] (m p : Nat) (f : Nat → R)
    (hf : ∀ i, f (m + i) = f i) :
    (∑ i ∈ Finset.range p, f i) =
      (p / m) • (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range (p % m), f i := by
  calc
    (∑ i ∈ Finset.range p, f i) =
        ∑ i ∈ Finset.range ((p / m) * m + p % m), f i := by rw [Nat.div_add_mod']
    _ = (p / m) • (∑ i ∈ Finset.range m, f i) +
        ∑ i ∈ Finset.range (p % m), f i := by
      rw [Finset.sum_range_add, sum_periodic_blocks m f hf]
      simp_rw [periodic_shift m f hf (p / m)]

/-- Only `m + p % m` terms are evaluated, even when `p` is a 32-bit prime.
The first `p % m` data rows have one extra preimage. -/
def momentSum {R : Type*} [Semiring R] (p m : Nat) (hm : 0 < m) (f : Fin m → R) : R :=
  (p / m : Nat) * (∑ i, f i) +
    ∑ i : Fin (p % m), f (Fin.castLE (Nat.le_of_lt (Nat.mod_lt p hm)) i)

theorem momentSum_eq {R : Type*} [Semiring R] (p m : Nat) (hm : 0 < m)
    (f : Fin m → R) : momentSum p m hm f = ∑ i : Fin p, expand hm f i := by
  let g : Nat → R := fun i => f (row m hm i)
  have hg : ∀ i, g (m + i) = g i := by
    intro i
    dsimp [g, row]
    congr 1
    apply Fin.ext
    simp
  have hall : (∑ i ∈ Finset.range m, g i) = ∑ i : Fin m, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [g]
    apply congrArg f
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  have hprefix : (∑ i ∈ Finset.range (p % m), g i) =
      ∑ i : Fin (p % m), f (Fin.castLE (Nat.le_of_lt (Nat.mod_lt p hm)) i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [g]
    apply congrArg f
    apply Fin.ext
    exact Nat.mod_eq_of_lt (i.isLt.trans (Nat.mod_lt p hm))
  have hs := sum_periodic m p g hg
  rw [hall, hprefix, nsmul_eq_mul] at hs
  simpa only [momentSum, expand, g, ← Fin.sum_univ_eq_sum_range] using hs.symm

def mean (p m : Nat) (hm : 0 < m) (data : Fin m → ℚ) : ℚ :=
  momentSum p m hm data / (p : ℚ)

def variance (p m : Nat) (hm : 0 < m) (data : Fin m → ℚ) : ℚ :=
  let center := mean p m hm data
  momentSum p m hm (fun i => (data i - center) ^ 2) / (p : ℚ)

theorem mean_eq (p m : Nat) (hm : 0 < m) (data : Fin m → ℚ) :
    mean p m hm data = rationalPopulationMean (expand hm data (p := p)) := by
  rw [mean, momentSum_eq]
  rfl

theorem variance_eq (p m : Nat) (hm : 0 < m) (data : Fin m → ℚ) :
    variance p m hm data = rationalPopulationVariance (expand hm data (p := p)) := by
  rw [variance, momentSum_eq, mean_eq]
  rfl

theorem variance_nonneg (p m : Nat) (hm : 0 < m) (data : Fin m → ℚ) :
    0 ≤ variance p m hm data := by
  rw [variance, momentSum_eq]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

end Stochastic.Residue
