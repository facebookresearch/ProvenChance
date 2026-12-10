-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.LimitedMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

/-! A finite certificate language for moment calculations. A monomial may
repeat a site through its exponent. Its total degree bounds the number of
distinct sites needed for independence. Marginal moment integrability is
derived from the declared L^k contract, including constant monomials. -/

namespace Stochastic.MomentPolynomial

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]

structure Monomial (ι : Type*) [DecidableEq ι] where
  sites : Finset ι
  exponent : ι → Nat
  positive : ∀ i ∈ sites, 0 < exponent i
  coefficient : ℝ

def Monomial.degree (term : Monomial ι) : Nat := ∑ i ∈ term.sites, term.exponent i

theorem Monomial.card_le_degree (term : Monomial ι) : term.sites.card ≤ term.degree := by
  have h : (∑ i ∈ term.sites, (1 : Nat)) ≤ ∑ i ∈ term.sites, term.exponent i :=
    Finset.sum_le_sum (fun i hi => term.positive i hi)
  simpa [Monomial.degree] using h

theorem Monomial.exponent_le_degree (term : Monomial ι) {i : ι} (hi : i ∈ term.sites) :
    term.exponent i ≤ term.degree :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

noncomputable def Monomial.value (term : Monomial ι) (X : ι → Ω → ℝ) (omega : Ω) : ℝ :=
  term.coefficient * ∏ i ∈ term.sites, X i omega ^ term.exponent i

noncomputable def Monomial.independentMoment (term : Monomial ι) (X : ι → Ω → ℝ)
    (P : Measure Ω) : ℝ :=
  term.coefficient * ∏ i ∈ term.sites, ∫ omega, X i omega ^ term.exponent i ∂P

theorem power_integrable {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} {k n : Nat}
    (hf : MemLp f k P) (hn : n ≤ k) : Integrable (fun omega => f omega ^ n) P := by
  have hp : MemLp f n P := hf.mono_exponent (Nat.cast_le.mpr hn)
  apply (integrable_norm_iff (hf.aestronglyMeasurable.pow n)).mp
  simpa only [norm_pow, Pi.pow_def] using hp.integrable_norm_pow'

theorem Monomial.integrable {P : Measure Ω} {X : ι → Ω → ℝ} {k : Nat}
    (term : Monomial ι) (hX : LimitedIndependent k X P) (hdegree : term.degree ≤ k)
    (hLp : ∀ i ∈ term.sites, MemLp (X i) k P) : Integrable (term.value X) P := by
  let := hX.probability
  have hprod := hX.integrable_finset_prod_comp term.sites (term.card_le_degree.trans hdegree)
    (fun i (x : ℝ) => x^term.exponent i)
    (fun i hi => (hLp i hi).aemeasurable) (fun _ _ => measurable_id.pow_const _)
    (fun i hi => power_integrable (hLp i hi) ((term.exponent_le_degree hi).trans hdegree))
  exact hprod.const_mul term.coefficient

/-- A checked monomial expectation uses only its distinct sites; repeated
factors are collected in their single marginal moment. -/
theorem Monomial.integral {P : Measure Ω} {X : ι → Ω → ℝ} {k : Nat}
    (term : Monomial ι) (hX : LimitedIndependent k X P) (hdegree : term.degree ≤ k)
    (hLp : ∀ i ∈ term.sites, MemLp (X i) k P) :
    (∫ omega, term.value X omega ∂P) = term.independentMoment X P := by
  simp only [Monomial.value, Monomial.independentMoment, integral_const_mul]
  congr 1
  exact hX.integral_finset_prod_comp term.sites (term.card_le_degree.trans hdegree)
    (fun i (x : ℝ) => x^term.exponent i)
    (fun i hi => (hLp i hi).aemeasurable) (fun _ _ => measurable_id.pow_const _)

noncomputable def value (terms : List (Monomial ι)) (X : ι → Ω → ℝ) (omega : Ω) : ℝ :=
  (terms.map (fun term => term.value X omega)).sum

noncomputable def independentMoment (terms : List (Monomial ι)) (X : ι → Ω → ℝ)
    (P : Measure Ω) : ℝ := (terms.map (fun term => term.independentMoment X P)).sum

omit [MeasurableSpace Ω] in
theorem value_nil (X : ι → Ω → ℝ) : value [] X = fun _ => 0 := by
  funext omega
  rfl

omit [MeasurableSpace Ω] in
theorem value_cons (term : Monomial ι) (terms : List (Monomial ι)) (X : ι → Ω → ℝ) :
    value (term::terms) X = fun omega => term.value X omega + value terms X omega := by
  funext omega
  rfl

theorem integrable {P : Measure Ω} {X : ι → Ω → ℝ} {k : Nat} (terms : List (Monomial ι))
    (hX : LimitedIndependent k X P) (hdegree : ∀ term ∈ terms, term.degree ≤ k)
    (hLp : ∀ term ∈ terms, ∀ i ∈ term.sites, MemLp (X i) k P) : Integrable (value terms X) P := by
  let := hX.probability
  induction terms with
  | nil => rw [value_nil]; exact integrable_const (0 : ℝ)
  | cons term terms ih =>
      have ht := term.integrable hX (hdegree term (by simp)) (hLp term (by simp))
      have hs := ih (fun t h => hdegree t (by simp [h])) (fun t h => hLp t (by simp [h]))
      rw [value_cons]
      simpa only [Pi.add_def] using ht.add hs

theorem integral {P : Measure Ω} {X : ι → Ω → ℝ} {k : Nat} (terms : List (Monomial ι))
    (hX : LimitedIndependent k X P) (hdegree : ∀ term ∈ terms, term.degree ≤ k)
    (hLp : ∀ term ∈ terms, ∀ i ∈ term.sites, MemLp (X i) k P) :
    (∫ omega, value terms X omega ∂P) = independentMoment terms X P := by
  induction terms with
  | nil => simp only [value_nil, independentMoment, List.map_nil, List.sum_nil, integral_zero]
  | cons term terms ih =>
      have ht := term.integrable hX (hdegree term (by simp)) (hLp term (by simp))
      have hs := integrable terms hX (fun t h => hdegree t (by simp [h]))
        (fun t h => hLp t (by simp [h]))
      rw [value_cons]
      simp only [independentMoment, List.map_cons, List.sum_cons]
      rw [integral_add ht hs, term.integral hX (hdegree term (by simp)) (hLp term (by simp))]
      congr 1
      exact ih (fun t h => hdegree t (by simp [h])) (fun t h => hLp t (by simp [h]))

/-- An analysis certificate transfers from independent reference variables
to a limited-independent generator when it uses moments of degree at most k. -/
theorem integral_transfer {P : Measure Ω} {X : ι → Ω → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {Y : ι → Ω' → ℝ} {k : Nat}
    (terms : List (Monomial ι)) (hX : LimitedIndependent k X P) (hY : LimitedIndependent k Y Q)
    (hdegree : ∀ term ∈ terms, term.degree ≤ k)
    (hLpX : ∀ term ∈ terms, ∀ i ∈ term.sites, MemLp (X i) k P)
    (hLpY : ∀ term ∈ terms, ∀ i ∈ term.sites, MemLp (Y i) k Q)
    (hmoments : ∀ term ∈ terms, ∀ i ∈ term.sites,
      (∫ omega, X i omega ^ term.exponent i ∂P) = ∫ omega, Y i omega ^ term.exponent i ∂Q) :
    (∫ omega, value terms X omega ∂P) = ∫ omega, value terms Y omega ∂Q := by
  rw [integral terms hX hdegree hLpX, integral terms hY hdegree hLpY]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term ht
  simp only [Monomial.independentMoment]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => hmoments term ht i hi)

end Stochastic.MomentPolynomial
