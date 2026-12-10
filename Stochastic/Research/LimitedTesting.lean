-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Polynomial
public import Stochastic.Tape
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-!
# Testing under the canonical mean-only limited-independence null

The null contains all laws of bounded sequences with the specified coordinate
means and independence on every tuple of at most `k` distinct coordinates.
Marginals need not coincide. A common canonical supermartingale cannot increase
after `k` observations. The construction below forces each requested history
on a positive atom; it never selects a conditional-expectation version at a
null point. A constant tail supplies an actual infinite sequence.
-/

namespace Stochastic.LimitedTesting

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

private theorem twice_fin_sum (p : Nat) :
    2 * (∑ i : Fin p, (i.val : ℝ)) = (p : ℝ) * ((p : ℝ) - 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    nlinarith

section MeanMap

variable {p : Nat} [Fact p.Prime]

noncomputable def center (mu a : ℝ) : ℝ :=
  ((p : ℝ) * mu - a) / ((p : ℝ) - 1)

noncomputable def margin (mu a : ℝ) : ℝ :=
  if center (p := p) mu a = a then
    min (center (p := p) mu a) (1 - center (p := p) mu a) / 2
  else min (min (center (p := p) mu a) (1 - center (p := p) mu a))
    |center (p := p) mu a - a| / 2

noncomputable def rank (i : Fin p) : ℝ :=
  (2 * (i.val : ℝ) - (p : ℝ)) / (p : ℝ)

theorem center_mem {mu a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hleft : 1 < (p : ℝ) * mu) (hright : 1 < (p : ℝ) * (1-mu)) :
    center (p := p) mu a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp : 1 < (p : ℝ) := by
    exact_mod_cast (Nat.Prime.one_lt Fact.out)
  constructor
  · apply div_pos _ (by linarith)
    linarith [ha.2]
  · apply (div_lt_one (by linarith : 0 < (p : ℝ)-1)).mpr
    nlinarith [ha.1]

omit [Fact p.Prime] in
theorem margin_pos_le {mu a : ℝ}
    (hc : center (p := p) mu a ∈ Set.Ioo (0 : ℝ) 1) :
    0 < margin (p := p) mu a ∧
      margin (p := p) mu a ≤ center (p := p) mu a / 2 ∧
      margin (p := p) mu a ≤ (1-center (p := p) mu a) / 2 := by
  unfold margin
  split_ifs with h
  · constructor
    · exact div_pos (lt_min hc.1 (sub_pos.mpr hc.2)) (by norm_num)
    · constructor <;> apply div_le_div_of_nonneg_right _ (by norm_num)
      · exact min_le_left _ _
      · exact min_le_right _ _
  · have hd : 0 < |center (p := p) mu a-a| := abs_pos.mpr (sub_ne_zero.mpr h)
    constructor
    · exact div_pos (lt_min (lt_min hc.1 (sub_pos.mpr hc.2)) hd) (by norm_num)
    · constructor <;> apply div_le_div_of_nonneg_right _ (by norm_num)
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)

theorem rank_mem (i : Fin p) (hi : i ≠ 0) :
    rank i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Nat.Prime.pos Fact.out)
  have hil : (0 : ℝ) < i.val := by
    have : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    exact_mod_cast this
  have hir : (i.val : ℝ) < p := by exact_mod_cast i.isLt
  constructor
  · apply (lt_div_iff₀ hp).mpr
    linarith
  · apply (div_lt_iff₀ hp).mpr
    linarith

theorem rank_ne_zero (hp : Odd p) (i : Fin p) : rank i ≠ 0 := by
  intro h
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero Fact.out)
  have he : 2 * (i.val : ℝ) = (p : ℝ) := by
    have := (div_eq_zero_iff).mp h
    rcases this with h | h
    · linarith
    · exact False.elim (hp0 h)
  have hn : 2 * i.val = p := by exact_mod_cast he
  obtain ⟨m, hm⟩ := hp
  omega

theorem sum_rank : (∑ i : Fin p, rank i) = -1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero Fact.out)
  unfold rank
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [twice_fin_sum]
  field_simp
  ring

/-- A bounded mean-preserving map with a unique preimage of the chosen value.
The zero field element is that preimage, including when the chosen value equals
the mean or is an endpoint. -/
structure MeanAtom (mu a : ℝ) where
  value : Fin p → ℝ
  at_zero : value 0 = a
  bounded : ∀ i, value i ∈ Set.Icc (0 : ℝ) 1
  mean_sum : (∑ i, value i) = (p : ℝ) * mu
  only_zero : ∀ i, value i = a → i = 0

noncomputable def meanAtom (mu a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hp : Odd p) (hleft : 1 < (p : ℝ)*mu) (hright : 1 < (p : ℝ)*(1-mu)) :
    MeanAtom (p := p) mu a := by
  let w := center (p := p) mu a
  let d := margin (p := p) mu a
  have hw : 0 < w ∧ w < 1 := center_mem ha hleft hright
  have hd : 0 < d ∧ d ≤ w/2 ∧ d ≤ (1-w)/2 := margin_pos_le hw
  refine ⟨fun i => if i = 0 then a else w+d*rank i, by simp, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simpa [hi] using ha
    · simp only [hi, ↓reduceIte]
      have hr := rank_mem i hi
      have hl : -d < d*rank i := by
        simpa using mul_lt_mul_of_pos_left hr.1 hd.1
      have hu : d*rank i < d := by
        simpa using mul_lt_mul_of_pos_left hr.2 hd.1
      constructor <;> linarith [hd.2.1, hd.2.2, hw.1, hw.2]
  · have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero Fact.out)
    have hsum : (∑ i : Fin p, if i = 0 then a else w+d*rank i) =
        (∑ i : Fin p, (w+d*rank i)) + (a-(w-d)) := by
      classical
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (0 : Fin p))
          (fun i : Fin p => if i = 0 then a else w+d*rank i),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (s := Finset.univ)
          (f := fun i : Fin p => w+d*rank i) (Finset.mem_univ (0 : Fin p))]
      have he : (∑ i ∈ (Finset.univ : Finset (Fin p)) \ {0},
          if i = 0 then a else w+d*rank i) =
          ∑ i ∈ (Finset.univ : Finset (Fin p)) \ {0}, (w+d*rank i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hi
        simp [hi.2]
      rw [he]
      simp only [ite_true, rank, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub,
        neg_div, div_self hp0]
      ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rank]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [w, center]
    have hp1 : (p : ℝ)-1 ≠ 0 := by
      have : (1 : ℝ) < p := by exact_mod_cast (Nat.Prime.one_lt Fact.out)
      linarith
    field_simp
    ring
  · intro i he
    by_contra hi
    simp only [hi, ↓reduceIte] at he
    by_cases hwa : w = a
    · have hdz : d ≠ 0 := ne_of_gt hd.1
      have hrz := rank_ne_zero hp i
      have : d*rank i = 0 := by linarith
      exact (mul_ne_zero hdz hrz) this
    · have hbound : d ≤ |w-a|/2 := by
        dsimp [d, margin]
        rw [ite_eq_right hwa]
        exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      have hr := rank_mem i hi
      have habs : |w-a| < d := by
        have hl : -d < d*rank i := by
          simpa using mul_lt_mul_of_pos_left hr.1 hd.1
        have hu : d*rank i < d := by
          simpa using mul_lt_mul_of_pos_left hr.2 hd.1
        rw [abs_lt]
        constructor <;> linarith
      have hdist : 0 < |w-a| := abs_pos.mpr (sub_ne_zero.mpr hwa)
      linarith

theorem MeanAtom.uniform_mean {mu a : ℝ} (g : MeanAtom (p := p) mu a) :
    (∫ i, g.value i ∂(uniformLaw p (Nat.Prime.pos Fact.out)).toMeasure) = mu := by
  rw [uniform_expectation (Nat.Prime.pos Fact.out), populationMean, g.mean_sum]
  exact mul_div_cancel_left₀ mu (by exact_mod_cast (Nat.Prime.ne_zero Fact.out))

end MeanMap

/-- The full canonical null, with no common-marginal restriction. -/
structure MeanOnlyNull (k : Nat) (mu : ℝ) (P : Measure (Nat → ℝ)) : Prop where
  probability : IsProbabilityMeasure P
  bounded : ∀ i, ∀ᵐ omega ∂P, omega i ∈ Set.Icc (0 : ℝ) 1
  coordinate_mean : ∀ i, (∫ omega, omega i ∂P) = mu
  independent : ∀ (t : Nat) (select : Fin t → Nat), Function.Injective select → t ≤ k →
    iIndepFun (fun i (omega : Nat → ℝ) => omega (select i)) P

theorem MeanOnlyNull.integrable_coordinate {k : Nat} {mu : ℝ} {P : Measure (Nat → ℝ)}
    (hP : MeanOnlyNull k mu P) (i : Nat) : Integrable (fun omega => omega i) P := by
  let := hP.probability
  apply (integrable_const (1 : ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable
  filter_upwards [hP.bounded i] with omega h
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem MeanOnlyNull.square_integrable_coordinate {k : Nat} {mu : ℝ}
    {P : Measure (Nat → ℝ)} (hP : MeanOnlyNull k mu P) (i : Nat) :
    MemLp (fun omega => omega i) 2 P := by
  let := hP.probability
  exact memLp_of_bounded (hP.bounded i) (measurable_pi_apply i).aestronglyMeasurable 2

/-- Fresh proof coordinates for a selected tuple. Tail coordinates receive
distinct points outside the finite prefix; their observation maps are constant. -/
def selectedPoints {p N k t : Nat} (select : Fin t → Nat) (htk : t ≤ k)
    (hNkp : N+k ≤ p) : Fin t → Fin p :=
  fun i => if h : select i < N then ⟨select i, by omega⟩ else ⟨N+i.val, by omega⟩

theorem selectedPoints_injective {p N k t : Nat} (select : Fin t → Nat)
    (hinj : Function.Injective select) (htk : t ≤ k) (hNkp : N+k ≤ p) :
    Function.Injective (selectedPoints select htk hNkp) := by
  intro i j he
  have hv := congrArg Fin.val he
  by_cases hi : select i < N <;> by_cases hj : select j < N
  · apply hinj
    simpa only [selectedPoints, hi, hj, ↓reduceDIte] using hv
  · simp only [selectedPoints, hi, hj, ↓reduceDIte] at hv
    omega
  · simp only [selectedPoints, hi, hj, ↓reduceDIte] at hv
    omega
  · apply Fin.ext
    simp only [selectedPoints, hi, hj, ↓reduceDIte] at hv
    omega

section ForcingLaw

variable {p N : Nat} [Fact p.Prime]

/-- A finite polynomial prefix followed by the constant mean. The tail is
independent of every other coordinate, including all other tail coordinates. -/
noncomputable def forcedSequence {k : Nat} (mu : ℝ) (a : Fin N → ℝ)
    (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p)
    (seed : Fin k → Fin p) : Nat → ℝ :=
  fun i => if h : i < N then (atoms ⟨i, h⟩).value
    (PolynomialGenerator.index seed ⟨i, by omega⟩) else mu

noncomputable def forcedLaw (k : Nat) (mu : ℝ) (a : Fin N → ℝ)
    (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p) : Measure (Nat → ℝ) :=
  ((PolynomialGenerator.seedProgram (p := p) k).law.map
    (forcedSequence mu a atoms hNp)).toMeasure

instance (k : Nat) (mu : ℝ) (a : Fin N → ℝ)
    (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p) :
    IsProbabilityMeasure (forcedLaw k mu a atoms hNp) := by
  unfold forcedLaw
  infer_instance

theorem forcedLaw_eq_map (k : Nat) (mu : ℝ) (a : Fin N → ℝ)
    (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p) :
    forcedLaw k mu a atoms hNp = (PolynomialGenerator.seedProgram (p := p) k).law.toMeasure.map
      (forcedSequence mu a atoms hNp) := by
  unfold forcedLaw
  exact (PMF.toMeasure_map _ _ (Measurable.of_discrete)).symm

theorem forcedSequence_bounded {k : Nat} (mu : ℝ) (hmu : mu ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin N → ℝ) (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p)
    (seed : Fin k → Fin p) (i : Nat) :
    forcedSequence mu a atoms hNp seed i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold forcedSequence
  split_ifs with hi
  · exact (atoms ⟨i, hi⟩).bounded _
  · exact hmu

theorem forcedLaw_mean {k : Nat} (hk : 1 ≤ k) (hkp : k ≤ p) (mu : ℝ)
    (a : Fin N → ℝ) (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p) (i : Nat) :
    (∫ omega, omega i ∂forcedLaw k mu a atoms hNp) = mu := by
  rw [forcedLaw_eq_map, integral_map (f := fun omega : Nat → ℝ => omega i)
    (Measurable.of_discrete (f := forcedSequence mu a atoms hNp)).aemeasurable
    (measurable_pi_apply i).stronglyMeasurable.aestronglyMeasurable]
  by_cases hi : i < N
  · simp only [forcedSequence, hi, ↓reduceDIte]
    rw [← integral_map (f := (atoms ⟨i, hi⟩).value) (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete).stronglyMeasurable.aestronglyMeasurable,
      PMF.toMeasure_map _ _ (Measurable.of_discrete), PolynomialGenerator.index_law hk hkp]
    exact (atoms ⟨i, hi⟩).uniform_mean
  · simp [forcedSequence, hi]

theorem forcedLaw_independent {k t : Nat} (mu : ℝ) (a : Fin N → ℝ)
    (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p) (hNkp : N+k ≤ p)
    (select : Fin t → Nat) (hinj : Function.Injective select) (htk : t ≤ k) :
    iIndepFun (fun i (omega : Nat → ℝ) => omega (select i)) (forcedLaw k mu a atoms hNp) := by
  have hkp : k ≤ p := by omega
  have hpoly := PolynomialGenerator.independent_tuple (selectedPoints select htk hNkp)
    (selectedPoints_injective select hinj htk hNkp) htk hkp
  have htrans := hpoly.comp
    (fun i z => if h : select i < N then (atoms ⟨select i, h⟩).value z else mu)
    (fun _ => Measurable.of_discrete)
  have hsource : iIndepFun (fun i seed => forcedSequence mu a atoms hNp seed (select i))
      (PolynomialGenerator.seedProgram (p := p) k).law.toMeasure := by
    convert htrans using 1
    funext i seed
    by_cases hi : select i < N <;>
      simp [forcedSequence, selectedPoints, hi]
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    (measurable_pi_apply (select i)).aemeasurable)).mpr
  calc
    _ = (PolynomialGenerator.seedProgram (p := p) k).law.toMeasure.map
        (fun seed i => forcedSequence mu a atoms hNp seed (select i)) := by
      rw [forcedLaw_eq_map, Measure.map_map (Measurable.of_eval
        (fun i => measurable_pi_apply (select i))) (Measurable.of_discrete)]
      rfl
    _ = Measure.pi (fun i => (PolynomialGenerator.seedProgram (p := p) k).law.toMeasure.map
        (fun seed => forcedSequence mu a atoms hNp seed (select i))) :=
      hsource.map_fun_eq_pi_map (fun _ => (Measurable.of_discrete).aemeasurable)
    _ = _ := by
      congr 1
      funext i
      rw [forcedLaw_eq_map, Measure.map_map (measurable_pi_apply (select i))
        (Measurable.of_discrete)]
      rfl

theorem forcedLaw_null {k : Nat} (hk : 1 ≤ k) (mu : ℝ) (hmu : mu ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin N → ℝ) (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p)
    (hNkp : N+k ≤ p) : MeanOnlyNull k mu (forcedLaw k mu a atoms hNp) := by
  constructor
  · infer_instance
  · intro i
    rw [forcedLaw_eq_map]
    apply (ae_map_iff (Measurable.of_discrete).aemeasurable
      ((measurable_pi_apply i) measurableSet_Icc)).mpr
    exact ae_of_all _ (fun seed => forcedSequence_bounded mu hmu a atoms hNp seed i)
  · exact forcedLaw_mean hk (by omega) mu a atoms hNp
  · intro t select hinj htk
    exact forcedLaw_independent mu a atoms hNp hNkp select hinj htk

theorem forcedSequence_prefix_zero {k n : Nat} (mu : ℝ) (a : Fin N → ℝ)
    (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p) (hnN : n ≤ N) :
    Tape.take n (forcedSequence mu a atoms hNp (0 : Fin k → Fin p)) =
      fun i => a (Fin.castLE hnN i) := by
  funext i
  have hi : i.val < N := lt_of_lt_of_le i.isLt hnN
  simp only [Tape.take, forcedSequence, hi, ↓reduceDIte, PolynomialGenerator.index_zero]
  exact (atoms ⟨i.val, hi⟩).at_zero

/-- The requested history is exactly the zero-coefficient atom. Its mass is
strictly positive, independent of ties or endpoint values in that history. -/
theorem forcedSequence_prefix_iff_zero {k n : Nat} (mu : ℝ) (a : Fin N → ℝ)
    (atoms : ∀ j, MeanAtom (p := p) mu (a j)) (hNp : N ≤ p)
    (hkn : k ≤ n) (hnN : n ≤ N) (seed : Fin k → Fin p) :
    Tape.take n (forcedSequence mu a atoms hNp seed) =
        (fun i => a (Fin.castLE hnN i)) ↔ seed = 0 := by
  constructor
  · intro he
    have hkp : k ≤ p := by omega
    let points : Fin k → Fin p := Fin.castLE hkp
    have hinj : Function.Injective points := by
      intro i j h
      apply Fin.ext
      exact congrArg (fun value : Fin p => value.val) h
    have hzero (i : Fin k) : PolynomialGenerator.index seed (points i) = 0 := by
      let j : Fin n := Fin.castLE hkn i
      have hj : j.val < N := lt_of_lt_of_le j.isLt hnN
      have hvalue := congrFun he j
      change forcedSequence mu a atoms hNp seed j.val = a (Fin.castLE hnN j) at hvalue
      simp only [forcedSequence, hj, ↓reduceDIte] at hvalue
      exact (atoms ⟨j.val, hj⟩).only_zero _ hvalue
    apply PolynomialGenerator.tuple_injective points hinj
    funext i
    change PolynomialGenerator.index seed (points i) = PolynomialGenerator.index 0 (points i)
    rw [hzero, PolynomialGenerator.index_zero]
  · rintro rfl
    exact forcedSequence_prefix_zero mu a atoms hNp hnN

end ForcingLaw

theorem exists_large_prime (N k : Nat) (mu : ℝ) (hmu0 : 0 < mu) (hmu1 : mu < 1) :
    ∃ p : Nat, p.Prime ∧ Odd p ∧ N+k ≤ p ∧
      1 < (p : ℝ)*mu ∧ 1 < (p : ℝ)*(1-mu) := by
  obtain ⟨b, hb⟩ := exists_nat_gt (max ((N+k+3 : Nat) : ℝ) (max (1/mu) (1/(1-mu))))
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes b
  have hlarge : max ((N+k+3 : Nat) : ℝ) (max (1/mu) (1/(1-mu))) < (p : ℝ) :=
    hb.trans_le (by exact_mod_cast hbp)
  have hsize : N+k+3 < p := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hlarge)
  have hleft : 1/mu < (p : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlarge
  have hright : 1/(1-mu) < (p : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlarge
  exact ⟨p, hp, hp.odd_of_ne_two (by omega), by omega,
    (div_lt_iff₀ hmu0).mp hleft, (div_lt_iff₀ (by linarith)).mp hright⟩

theorem measurable_take_history (n : Nat) :
    Measurable[Tape.history n] (Tape.take (α := ℝ) n) := by
  have hr : Measurable[Tape.history n]
      ((Finset.range n).restrict : (Nat → ℝ) → _) := comap_measurable _
  have hd : Measurable (fun values : (Finset.range n) → ℝ =>
      fun i : Fin n => values ⟨i.val, Finset.mem_range.mpr i.isLt⟩) :=
    Measurable.of_eval (fun i => measurable_pi_apply
      (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range n))
  exact hd.comp hr

/-- A fixed collection of canonical functions, common to all null laws. -/
def canonicalProcess (M : ∀ n : Nat, (Fin n → ℝ) → ℝ) (n : Nat) (omega : Nat → ℝ) : ℝ :=
  M n (Tape.take n omega)

/-- A common supermartingale valid under every law in the mean-only `k`-wise
null cannot increase on any bounded history after `k` observations. The proof
constructs each required law and its positive history atom. Nonnegativity of
the process is unnecessary for this stronger conclusion. -/
theorem no_later_increase (k : Nat) (hk : 1 ≤ k) (mu : ℝ) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (M : ∀ n : Nat, (Fin n → ℝ) → ℝ)
    (valid : ∀ P : Measure (Nat → ℝ), MeanOnlyNull k mu P →
      Supermartingale (canonicalProcess M) Tape.history P)
    (n : Nat) (hkn : k ≤ n) (v : Fin n → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : M (n+1) (Fin.snoc v x) ≤ M n v := by
  obtain ⟨p, hp, hpodd, hsize, hleft, hright⟩ := exists_large_prime (n+1) k mu hmu0 hmu1
  let : Fact p.Prime := ⟨hp⟩
  let a : Fin (n+1) → ℝ := Fin.snoc v x
  have ha (j : Fin (n+1)) : a j ∈ Set.Icc (0 : ℝ) 1 := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [a] using hx
    · simpa [a] using hv i
  let atoms (j : Fin (n+1)) : MeanAtom (p := p) mu (a j) :=
    meanAtom mu (a j) (ha j) hpodd hleft hright
  have hNp : n+1 ≤ p := by omega
  have hnN : n ≤ n+1 := Nat.le_succ n
  have hagreement : (fun i : Fin n => a (Fin.castLE hnN i)) = v := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => ℝ) x v i
  let P := forcedLaw k mu a atoms hNp
  have hP : MeanOnlyNull k mu P :=
    forcedLaw_null hk mu ⟨hmu0.le, hmu1.le⟩ a atoms hNp hsize
  have hM := valid P hP
  let H : Set (Nat → ℝ) := {omega | Tape.take n omega = v}
  have hH : MeasurableSet[Tape.history n] H :=
    (measurable_take_history n) (measurableSet_singleton v)
  have hHglobal : MeasurableSet H := (Tape.history.le n) H hH
  have hpreimage : forcedSequence mu a atoms hNp ⁻¹' H =
      ({0} : Set (Fin k → Fin p)) := by
    ext seed
    change Tape.take n (forcedSequence mu a atoms hNp seed) = v ↔ seed = 0
    rw [← hagreement]
    exact forcedSequence_prefix_iff_zero mu a atoms hNp hkn hnN seed
  have hbefore : Tape.take n (forcedSequence mu a atoms hNp (0 : Fin k → Fin p)) = v := by
    rw [forcedSequence_prefix_zero mu a atoms hNp hnN, hagreement]
  have hafter : Tape.take (n+1) (forcedSequence mu a atoms hNp (0 : Fin k → Fin p)) = a := by
    simpa using forcedSequence_prefix_zero (k := k) mu a atoms hNp (Nat.le_refl (n+1))
  have hAE (j : Nat) : AEStronglyMeasurable (canonicalProcess M j)
      ((PolynomialGenerator.seedProgram (p := p) k).law.toMeasure.map
        (forcedSequence mu a atoms hNp)) := by
    rw [← forcedLaw_eq_map]
    exact (hM.integrable j).aestronglyMeasurable
  have hle := hM.setIntegral_le (Nat.le_succ n) hH
  change (∫ omega in H, canonicalProcess M (n+1) omega ∂forcedLaw k mu a atoms hNp) ≤
    (∫ omega in H, canonicalProcess M n omega ∂forcedLaw k mu a atoms hNp) at hle
  rw [forcedLaw_eq_map, setIntegral_map hHglobal (hAE (n+1)) (Measurable.of_discrete).aemeasurable,
    setIntegral_map hHglobal (hAE n) (Measurable.of_discrete).aemeasurable,
    hpreimage, integral_singleton, integral_singleton] at hle
  simp only [canonicalProcess, hbefore, hafter, smul_eq_mul] at hle
  have hmass : 0 < (PolynomialGenerator.seedProgram (p := p) k).law.toMeasure.real
      ({0} : Set (Fin k → Fin p)) := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PolynomialGenerator.seed_mass]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  exact (mul_le_mul_iff_of_pos_left hmass).mp hle

theorem history_zero : Tape.history (α := ℝ) 0 = ⊥ := by
  change MeasurableSpace.comap ((Finset.range 0).restrict) _ = ⊥
  simp only [Finset.range_zero]
  have hr : ((∅ : Finset Nat).restrict : (Nat → ℝ) → ((∅ : Finset Nat) → ℝ)) =
      fun _ => 0 := by
    funext omega i
    exact isEmptyElim i
  rw [hr, MeasurableSpace.comap_const]

/-- A genuine test can use the first observation and then freeze. This refutes
the stronger claim that universal validity under limited independence eliminates
all testing power. -/
def firstStepBet (mu lambda : ℝ) (n : Nat) : (Nat → ℝ) → ℝ :=
  if n = 0 then fun _ => 1 else fun omega => 1 + lambda * (omega 0 - mu)

theorem firstStepBet_adapted (mu lambda : ℝ) : StronglyAdapted Tape.history
    (firstStepBet mu lambda) := by
  intro n
  by_cases hn : n = 0
  · simp only [firstStepBet, hn, ↓reduceIte]
    exact stronglyMeasurable_const
  · have hc : Measurable[Tape.history n] (fun omega : Nat → ℝ => omega 0) :=
      (measurable_pi_apply (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)).comp
        (measurable_take_history n)
    simp only [firstStepBet, hn, ↓reduceIte]
    exact (measurable_const.add (measurable_const.mul
      (hc.sub measurable_const))).stronglyMeasurable

theorem firstStepBet_integrable {k : Nat} {mu : ℝ} {P : Measure (Nat → ℝ)}
    (hP : MeanOnlyNull k mu P) (lambda : ℝ) (n : Nat) :
    Integrable (firstStepBet mu lambda n) P := by
  let := hP.probability
  by_cases hn : n = 0
  · simpa only [firstStepBet, hn, ↓reduceIte] using integrable_const (1 : ℝ)
  · simpa only [firstStepBet, hn, ↓reduceIte, Pi.add_def, Pi.sub_def] using
      (integrable_const (1 : ℝ)).add
        (((hP.integrable_coordinate 0).sub (integrable_const mu)).const_mul lambda)

theorem firstStepBet_integral {k : Nat} {mu : ℝ} {P : Measure (Nat → ℝ)}
    (hP : MeanOnlyNull k mu P) (lambda : ℝ) (n : Nat) (hn : n ≠ 0) :
    (∫ omega, firstStepBet mu lambda n omega ∂P) = 1 := by
  let := hP.probability
  have hX := hP.integrable_coordinate 0
  simp only [firstStepBet, hn, ↓reduceIte]
  have hsub : Integrable (fun omega : Nat → ℝ => omega 0 - mu) P := by
    simpa only [Pi.sub_def] using hX.sub (integrable_const mu)
  rw [integral_add (integrable_const (1 : ℝ))
      (hsub.const_mul lambda), integral_const, integral_const_mul,
    integral_sub hX (integrable_const mu), hP.coordinate_mean 0, integral_const]
  simp

theorem firstStepBet_martingale {k : Nat} {mu : ℝ} {P : Measure (Nat → ℝ)}
    (hP : MeanOnlyNull k mu P) (lambda : ℝ) :
    Martingale (firstStepBet mu lambda) Tape.history P := by
  let := hP.probability
  let f : (Nat → ℝ) → ℝ := fun omega => 1 + lambda * (omega 0-mu)
  have hfint : Integrable f P := firstStepBet_integrable hP lambda 1
  have hfmean : (∫ omega, f omega ∂P) = 1 := firstStepBet_integral hP lambda 1 (by decide)
  apply (martingale_condExp f Tape.history P).congr (firstStepBet_adapted mu lambda)
  intro n
  by_cases hn : n = 0
  · subst n
    rw [history_zero, condExp_bot, hfmean]
    exact Filter.EventuallyEq.refl _ _
  · have hfmeas : StronglyMeasurable[Tape.history n] f := by
      simpa only [firstStepBet, hn, ↓reduceIte] using firstStepBet_adapted mu lambda n
    rw [condExp_of_stronglyMeasurable (Tape.history.le n) hfmeas hfint]
    exact Filter.EventuallyEq.of_eq (by simp only [firstStepBet, hn, ↓reduceIte]; rfl)

theorem firstStepBet_nonnegative {k : Nat} {mu : ℝ} {P : Measure (Nat → ℝ)}
    (hP : MeanOnlyNull k mu P) (hmu0 : 0 < mu) (lambda : ℝ)
    (hlambda0 : 0 ≤ lambda) (hlambda : lambda ≤ 1/mu) (n : Nat) :
    0 ≤ᵐ[P] firstStepBet mu lambda n := by
  by_cases hn : n = 0
  · exact ae_of_all _ (by intro omega; simp [firstStepBet, hn])
  · have hprod : lambda*mu ≤ 1 := (le_div_iff₀ hmu0).mp hlambda
    filter_upwards [hP.bounded 0] with omega h
    simp only [firstStepBet, hn, ↓reduceIte, Pi.zero_apply]
    nlinarith [mul_nonneg hlambda0 h.1]

theorem firstStepBet_alternative_power (mu nu lambda : ℝ) (hnu : mu < nu)
    (hlambda : 0 < lambda) :
    1 < ∫ omega, firstStepBet mu lambda 1 omega ∂Measure.dirac (fun _ : Nat => nu) := by
  rw [integral_dirac]
  simp only [firstStepBet, Nat.one_ne_zero, ↓reduceIte]
  linarith [mul_pos hlambda (sub_pos.mpr hnu)]

end Stochastic.LimitedTesting
