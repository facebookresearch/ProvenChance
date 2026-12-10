-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness
public import Stochastic.Analysis.Mean
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Stochastic.PairwiseGenerator

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {p : Nat} [Fact p.Prime]

instance : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr (Nat.Prime.two_le Fact.out)

def seedProgram : Program (Fin p × Fin p) :=
  (Program.uniform p (Nat.Prime.pos Fact.out)).pair
    (Program.uniform p (Nat.Prime.pos Fact.out))

@[simp] theorem seed_mass (seed : Fin p × Fin p) :
    (seedProgram (p := p)).law seed = (p : ENNReal)⁻¹ * (p : ENNReal)⁻¹ := by
  rcases seed with ⟨a, b⟩
  simp only [seedProgram, Program.law_pair_apply, Program.law_uniform, uniformLaw_apply]

/-- A deterministic affine generator. The seed has two base-`p` digits.
Distinct counters have uniform, independent outputs when the seed is uniform.
The complete stream is not claimed to be IID. -/
def index (seed : Fin p × Fin p) (counter : Fin p) : Fin p :=
  (ZMod.finEquiv p).symm
    ((ZMod.finEquiv p seed.1) * (ZMod.finEquiv p counter) + ZMod.finEquiv p seed.2)

theorem map_equiv_apply {α β : Type*} (mass : PMF α) (e : α ≃ β) (b : β) :
    mass.map e b = mass (e.symm b) := by
  classical
  have he (a : α) : b = e a ↔ a = e.symm b := by
    constructor
    · intro h
      exact ((congrArg e.symm h).trans (e.symm_apply_apply a)).symm
    · intro h
      rw [h, e.apply_symm_apply]
  simp only [PMF.map_apply, he, tsum_ite_eq]

noncomputable def pairEquiv (i j : Fin p) (hij : i ≠ j) :
    (Fin p × Fin p) ≃ (Fin p × Fin p) := by
  let e := (ZMod.finEquiv p).toEquiv
  have hd : e i - e j ≠ 0 := sub_ne_zero.mpr (fun h => hij (e.injective h))
  let transform : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) :=
    { toFun := fun ab => (ab.1 * e i + ab.2, ab.1 * e j + ab.2)
      invFun := fun uv => ((uv.1 - uv.2) / (e i - e j),
        uv.1 - ((uv.1 - uv.2) / (e i - e j)) * e i)
      left_inv := by
        intro ab
        apply Prod.ext <;> dsimp <;> field_simp <;> ring
      right_inv := by
        intro uv
        apply Prod.ext <;> dsimp <;> field_simp <;> ring }
  exact (e.prodCongr e).trans (transform.trans (e.symm.prodCongr e.symm))

theorem pairEquiv_apply (i j : Fin p) (hij : i ≠ j) (seed : Fin p × Fin p) :
    pairEquiv i j hij seed = (index seed i, index seed j) := rfl

/-- This law is for the actual finite generator and its stated seed law. -/
theorem pair_law (i j : Fin p) (hij : i ≠ j) :
    (seedProgram (p := p)).law.map (fun seed => (index seed i, index seed j)) =
      (seedProgram (p := p)).law := by
  ext result
  change ((seedProgram (p := p)).law.map (pairEquiv i j hij)) result = _
  rw [map_equiv_apply]
  simp only [seed_mass]

theorem index_law (i : Fin p) :
    (seedProgram (p := p)).law.map (fun seed => index seed i) =
      uniformLaw p (Nat.Prime.pos Fact.out) := by
  obtain ⟨j, hij⟩ := exists_ne i
  have h := congrArg (fun law : PMF (Fin p × Fin p) => law.map Prod.fst)
    (pair_law i j hij.symm)
  have hf : (seedProgram (p := p)).law.map Prod.fst =
      uniformLaw p (Nat.Prime.pos Fact.out) := by
    unfold seedProgram Program.pair
    rw [Program.law_joint_fst, Program.law_uniform]
  simpa only [PMF.map_comp, Function.comp_def, hf] using h

noncomputable def seedLaw : Measure (Fin p × Fin p) := (seedProgram (p := p)).law.toMeasure

instance : IsProbabilityMeasure (seedLaw (p := p)) := by unfold seedLaw; infer_instance

theorem index_measure (i : Fin p) :
    (seedLaw (p := p)).map (fun seed => index seed i) =
      (uniformLaw p (Nat.Prime.pos Fact.out)).toMeasure := by
  rw [seedLaw, PMF.toMeasure_map _ _ (Measurable.of_discrete), index_law]

theorem independent (i j : Fin p) (hij : i ≠ j) :
    IndepFun (fun seed => index seed i) (fun seed => index seed j) (seedLaw (p := p)) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_discrete).aemeasurable
    (Measurable.of_discrete).aemeasurable).mpr
  rw [index_measure, index_measure, seedLaw,
    PMF.toMeasure_map _ _ (Measurable.of_discrete), pair_law i j hij]
  unfold seedProgram
  simpa only [Program.law_uniform] using Program.law_pair_toMeasure
    (Program.uniform p (Nat.Prime.pos Fact.out)) (Program.uniform p (Nat.Prime.pos Fact.out))

def counters (n : Nat) (hnp : n ≤ p) (seed : Fin p × Fin p) : Fin n → Fin p :=
  fun i => index seed (Fin.castLE hnp i)

/-- Advance the counter directly. Repeatedly taking the tail of a function
vector would retain nested functions and make a native fold quadratic. -/
def foldCounters {α : Type*} (ops : MeanOps α) (data : Fin p → α) (seed : Fin p × Fin p) :
    (n k : Nat) → k+n ≤ p → α → α
  | 0, _k, _hk, initial => initial
  | n+1, k, hk, initial => foldCounters ops data seed n (k+1) (by omega)
      (ops.add initial (data (index seed ⟨k, by omega⟩)))

theorem foldCounters_eq {α : Type*} (ops : MeanOps α) (data : Fin p → α) (seed : Fin p × Fin p)
    (n k : Nat) (hk : k+n ≤ p) (initial : α) :
    foldCounters ops data seed n k hk initial =
      Program.foldValues (fun total i => ops.add total (data i)) n initial
        (fun i => index seed ⟨k+i.val, by omega⟩) := by
  induction n generalizing k initial with
  | zero => rfl
  | succ n ih =>
      simp only [foldCounters, Program.foldValues]
      rw [ih]
      congr 1
      funext i
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

/-- The same deterministic evaluation is available for rational, Float and
audited arithmetic. Its randomness budget is two base-`p` seed digits. -/
def evaluate {α : Type*} (ops : MeanOps α) (n : Nat) (hnp : n ≤ p)
    (data : Fin p → α) (seed : Fin p × Fin p) : α :=
  ops.divideByNat
    (foldCounters ops data seed n 0 (by simpa only [Nat.zero_add] using hnp) ops.zero) n

theorem evaluate_eq {α : Type*} (ops : MeanOps α) (n : Nat) (hnp : n ≤ p)
    (data : Fin p → α) (seed : Fin p × Fin p) :
    evaluate ops n hnp data seed = ops.divideByNat
      (Program.foldValues (fun total i => ops.add total (data i)) n ops.zero (counters n hnp seed)) n := by
  unfold evaluate
  rw [foldCounters_eq]
  simp only [Nat.zero_add]
  rfl

def estimate {α : Type*} (ops : MeanOps α) (n : Nat) (hnp : n ≤ p) (data : Fin p → α) :
    Program α := (seedProgram (p := p)).map (evaluate ops n hnp data)

theorem evaluate_real (n : Nat) (hnp : n ≤ p) (data : Fin p → ℝ) (seed : Fin p × Fin p) :
    evaluate MeanOps.real n hnp data seed = average data (counters n hnp seed) := by
  simp only [evaluate_eq, MeanOps.real, foldValues_sum, zero_add, average]

theorem observation_expectation (data : Fin p → ℝ) (i : Fin p) :
    (∫ seed, data (index seed i) ∂seedLaw) = populationMean data := by
  rw [← integral_map (f := data) (Measurable.of_discrete (f := fun seed => index seed i)).aemeasurable
    (Measurable.of_discrete).stronglyMeasurable.aestronglyMeasurable, index_measure]
  exact uniform_expectation (Nat.Prime.pos Fact.out) data

theorem observation_variance (data : Fin p → ℝ) (i : Fin p) :
    variance (fun seed => data (index seed i)) seedLaw = populationVariance data := by
  have h := variance_map (μ := seedLaw (p := p)) (X := data) (Y := fun seed => index seed i)
    (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable
  rw [index_measure, uniform_variance (Nat.Prime.pos Fact.out) data] at h
  simpa only [Function.comp_def] using h.symm

theorem expectation (n : Nat) (hn : 0 < n) (hnp : n ≤ p) (data : Fin p → ℝ) :
    (∫ seed, evaluate MeanOps.real n hnp data seed ∂seedLaw) = populationMean data := by
  simp_rw [evaluate_real, average, div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum]
  · simp only [counters, observation_expectation, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  · intro i _
    stoch_integrability

theorem variance (n : Nat) (hn : 0 < n) (hnp : n ≤ p) (data : Fin p → ℝ) :
    ProbabilityTheory.variance (evaluate MeanOps.real n hnp data) seedLaw =
      populationVariance data / (n : ℝ) := by
  have hs : ProbabilityTheory.variance (fun seed => ∑ i : Fin n,
      data (index seed (Fin.castLE hnp i))) seedLaw = (n : ℝ) * populationVariance data := by
    have h := IndepFun.variance_sum (s := Finset.univ)
      (X := fun i : Fin n => fun seed => data (index seed (Fin.castLE hnp i)))
      (μ := seedLaw (p := p)) (fun _ _ => by stoch_integrability)
      (fun i _ j _ hij => (independent _ _ (fun h => hij (Fin.castLE_injective hnp h))).comp
        (Measurable.of_discrete) (Measurable.of_discrete))
    have hfun : (∑ i : Fin n, fun seed => data (index seed (Fin.castLE hnp i))) =
        fun seed => ∑ i : Fin n, data (index seed (Fin.castLE hnp i)) := by
      funext seed
      simp only [Finset.sum_apply]
    rw [hfun] at h
    simpa only [observation_variance, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have he : evaluate MeanOps.real n hnp data =
      fun seed => (n : ℝ)⁻¹ * ∑ i : Fin n, data (index seed (Fin.castLE hnp i)) := by
    funext seed
    rw [evaluate_real]
    simp only [average, counters, div_eq_mul_inv, mul_comm]
  rw [he, variance_const_mul, hs]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

theorem chebyshev (n : Nat) (hn : 0 < n) (hnp : n ≤ p) (data : Fin p → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    seedLaw {seed | ε ≤ |evaluate MeanOps.real n hnp data seed - populationMean data|} ≤
      ENNReal.ofReal (populationVariance data / ((n : ℝ) * ε^2)) := by
  have h := meas_ge_le_variance_div_sq (μ := seedLaw (p := p))
    (X := evaluate MeanOps.real n hnp data) (by stoch_integrability) hε
  simpa only [expectation n hn hnp data, variance n hn hnp data, div_div, mul_comm]
    using h

omit [Fact p.Prime] in
theorem foldValues_hom {α β : Type*} (source : MeanOps α) (target : MeanOps β)
    (f : α → β) (hom : MeanOps.Hom source target f) (n : Nat)
    (data : Fin p → α) (initial : α) (indices : Fin n → Fin p) :
    f (Program.foldValues (fun total i => source.add total (data i)) n initial indices) =
      Program.foldValues (fun total i => target.add total (f (data i))) n (f initial) indices := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih => simp only [Program.foldValues, ih, hom.map_add]

theorem evaluate_hom {α β : Type*} (source : MeanOps α) (target : MeanOps β)
    (f : α → β) (hom : MeanOps.Hom source target f) (n : Nat) (hnp : n ≤ p)
    (data : Fin p → α) (seed : Fin p × Fin p) :
    f (evaluate source n hnp data seed) = evaluate target n hnp (f ∘ data) seed := by
  rw [evaluate_eq, evaluate_eq]
  rw [hom.map_divide, foldValues_hom source target f hom, hom.map_zero]
  rfl

/-- The finite-seed statistical bound applies to the actual rational fold,
without substituting an IID source for its deterministic affine generator. -/
theorem rational_chebyshev (n : Nat) (hn : 0 < n) (hnp : n ≤ p) (data : Fin p → ℚ)
    (ε : ℝ) (hε : 0 < ε) :
    seedLaw {seed | ε ≤ |((evaluate MeanOps.rational n hnp data seed : ℚ) : ℝ)-
      populationMean (fun i => (data i : ℝ))|} ≤
      ENNReal.ofReal (populationVariance (fun i => (data i : ℝ))/((n : ℝ)*ε^2)) := by
  have h := chebyshev n hn hnp (fun i => (data i : ℝ)) ε hε
  simpa only [evaluate_hom MeanOps.rational MeanOps.real (fun q : ℚ => (q : ℝ))
    MeanOps.rational_real_hom, Function.comp_def] using h

/-- Rational events and an outer-measure interface avoid evaluating a concrete
finite seed space merely to convert the real-valued theorem's statement. -/
theorem rational_outer_chebyshev (n : Nat) (hn : 0 < n) (hnp : n ≤ p)
    (data : Fin p → ℚ) (ε : ℚ) (hε : 0 < ε) :
    (seedProgram (p := p)).law.toOuterMeasure
      {seed | ε ≤ |evaluate MeanOps.rational n hnp data seed - rationalPopulationMean data|} ≤
      ENNReal.ofReal (rationalPopulationVariance data / ((n : ℚ) * ε ^ 2) : ℝ) := by
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have h := rational_chebyshev n hn hnp data ε hεR
  rw [← rationalPopulationMean_cast, ← rationalPopulationVariance_cast] at h
  have hset : {seed | ε ≤ |evaluate MeanOps.rational n hnp data seed - rationalPopulationMean data|} =
      {seed | (ε : ℝ) ≤ |((evaluate MeanOps.rational n hnp data seed : ℚ) : ℝ) -
        (rationalPopulationMean data : ℝ)|} := by
    ext seed
    exact_mod_cast (Iff.rfl : (ε ≤ |evaluate MeanOps.rational n hnp data seed - rationalPopulationMean data|) ↔ _)
  rw [hset, ← PMF.toMeasure_apply_eq_toOuterMeasure]
  simpa only [seedLaw, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow] using h

end Stochastic.PairwiseGenerator
