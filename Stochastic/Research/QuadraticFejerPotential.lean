-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticPrefixPotential
public import Stochastic.Research.FiniteFejerCounts
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod AddChar AffineQuadraticFejer
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

noncomputable def smoothedPotential (N : Nat) : ℂ :=
  ∑ x : ZMod p, (kernel N x : ℂ) * potential p x

/-- Exact finite Fourier convolution; no limit interchange is involved. -/
theorem smoothedPotential_fourier {N : Nat} (positive : 0 < N) :
    smoothedPotential p N = (p : ℂ)⁻¹ *
      ∑ t : ZMod p, ((frequencyCount N t : ℂ) / (N : ℂ)) * spectrum p t := by
  unfold smoothedPotential
  simp_rw [potential_expansion, Finset.mul_sum]
  have reorder :
      (∑ x : ZMod p, ∑ t : ZMod p,
        (kernel N x : ℂ) * ((p : ℂ)⁻¹ * (stdAddChar (t * x) * spectrum p t))) =
      (p : ℂ)⁻¹ * ∑ t : ZMod p,
        (∑ x : ZMod p, stdAddChar (-(x * (-t))) * (kernel N x : ℂ)) * spectrum p t := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [mul_neg, neg_neg, mul_comm x t]
    ring
  rw [reorder, ← Finset.mul_sum]
  apply congrArg ((p : ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro t _
  have coefficient := kernel_fourier (p := p) positive (-t)
  rw [ZMod.dft_apply] at coefficient
  simp only [smul_eq_mul, frequency_count_neg] at coefficient
  rw [coefficient]

/-- The pair-count formula retains all diagonal and cyclic-frequency contributions. -/
theorem frequency_weighted_sum (N : Nat) (f : ZMod p → ℂ) :
    (∑ t : ZMod p, (frequencyCount N t : ℂ) * f t) =
      ∑ j : Fin N, ∑ k : Fin N, f ((j.val : ZMod p) - (k.val : ZMod p)) := by
  unfold frequencyCount
  push_cast
  simp_rw [Finset.sum_mul]
  rw [AffineQuadraticFejer.sum_reorder]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem smoothedPotential_pairs {N : Nat} (positive : 0 < N) :
    smoothedPotential p N = (p : ℂ)⁻¹ / (N : ℂ) *
      ∑ j : Fin N, ∑ k : Fin N, spectrum p ((j.val : ZMod p) - (k.val : ZMod p)) := by
  rw [smoothedPotential_fourier p positive]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, frequency_weighted_sum]
  ring

theorem smoothedPotential_real (N : Nat) :
    (smoothedPotential p N).re = smooth N (realPotential p) 0 := by
  unfold smoothedPotential smooth realPotential
  simp only [Complex.re_sum, Complex.re_ofReal_mul, zero_add]

end Stochastic.AffineQuadraticGauss
