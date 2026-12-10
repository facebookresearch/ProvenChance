-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.MomentPolynomialOps

@[expose] public section

/-! Powers of weighted sums are constructed as checked moment certificates.
The degree bound and marginal-power obligations are derived from this
construction, rather than supplied as an unchecked expansion. -/

namespace Stochastic.MomentPolynomial

open MeasureTheory
open scoped BigOperators ENNReal

variable {ι Ω : Type*} [DecidableEq ι]

noncomputable def Monomial.linear (site : ι) (weight : ℝ) : Monomial ι where
  sites := {site}
  exponent _ := 1
  positive _ _ := by decide
  coefficient := weight

theorem Monomial.linear_degree (site : ι) (weight : ℝ) :
    (Monomial.linear site weight).degree = 1 := by
  simp only [Monomial.linear, Monomial.degree, Finset.sum_singleton]

theorem Monomial.linear_value (site : ι) (weight : ℝ) (X : ι → Ω → ℝ) :
    (Monomial.linear site weight).value X = fun omega => weight*X site omega := by
  funext omega
  simp only [Monomial.value, Monomial.linear, Finset.prod_singleton, pow_one]

noncomputable def linear {n : Nat} (weights : Fin n → ℝ) : List (Monomial (Fin n)) :=
  List.ofFn fun i => Monomial.linear i (weights i)

theorem linear_degree {n : Nat} (weights : Fin n → ℝ) :
    ∀ term ∈ linear weights, term.degree ≤ 1 := by
  intro term ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  rw [Monomial.linear_degree]

theorem value_linear {n : Nat} (weights : Fin n → ℝ) (X : Fin n → Ω → ℝ) :
    value (linear weights) X = fun omega => ∑ i : Fin n, weights i*X i omega := by
  funext omega
  simp only [value, linear, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun i _ => congrFun (Monomial.linear_value i (weights i) X) omega)

theorem value_linear_power {n : Nat} (weights : Fin n → ℝ) (m : Nat) (X : Fin n → Ω → ℝ) :
    value (power (linear weights) m) X = fun omega => (∑ i : Fin n, weights i*X i omega)^m := by
  rw [value_power, value_linear]
  rfl

variable [MeasurableSpace Ω]

theorem integrable_weighted_sum_power {n k m : Nat} {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (weights : Fin n → ℝ) (hX : LimitedIndependent k X P) (hm : m ≤ k)
    (hLp : ∀ i, MemLp (X i) k P) :
    Integrable (fun omega => (∑ i : Fin n, weights i*X i omega)^m) P := by
  rw [← value_linear_power]
  apply integrable _ hX
  · intro term ht
    exact (power_degree (linear weights) 1 m (linear_degree weights) term ht).trans
      (by simpa only [Nat.mul_one] using hm)
  · exact fun _ _ i _ => hLp i

theorem weighted_sum_power_transfer {n k m : Nat} {P : Measure Ω} {X : Fin n → Ω → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {Y : Fin n → Ω' → ℝ}
    (weights : Fin n → ℝ) (hX : LimitedIndependent k X P) (hY : LimitedIndependent k Y Q)
    (hm : m ≤ k) (hLpX : ∀ i, MemLp (X i) k P) (hLpY : ∀ i, MemLp (Y i) k Q)
    (hmoments : ∀ i j, j ≤ m → (∫ omega, X i omega^j ∂P) = ∫ omega, Y i omega^j ∂Q) :
    (∫ omega, (∑ i : Fin n, weights i*X i omega)^m ∂P) =
      ∫ omega, (∑ i : Fin n, weights i*Y i omega)^m ∂Q := by
  rw [← value_linear_power, ← value_linear_power]
  apply integral_transfer (power (linear weights) m) hX hY
  · intro term ht
    exact (power_degree (linear weights) 1 m (linear_degree weights) term ht).trans
      (by simpa only [Nat.mul_one] using hm)
  · exact fun _ _ i _ => hLpX i
  · exact fun _ _ i _ => hLpY i
  · intro term ht i hi
    apply hmoments i (term.exponent i)
    exact (term.exponent_le_degree hi).trans
      (by simpa only [Nat.mul_one] using power_degree (linear weights) 1 m (linear_degree weights) term ht)

end Stochastic.MomentPolynomial
