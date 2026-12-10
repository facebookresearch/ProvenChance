-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Bernoulli
public import Stochastic.Sampling.BitExecution
public import Stochastic.Sampling.BitEntropy
public import Stochastic.Numeric.IEEEUnitOrder

@[expose] public section

/-! Exact dyadic Bernoulli sampling by early binary comparison. The same
bounded bit term supplies the full law and the buffered IO implementation.
Endpoint probabilities query no entropy, and an interior probability stops
as soon as its binary comparison is decided. No Float arithmetic is used.
-/

namespace Stochastic.BitBernoulli

open EntropyBits
open scoped ENNReal

def numberEquiv (n : Nat) : (Fin n → Bool) ≃ Fin (2^n) :=
  (bigEndianEquiv n).symm.trans BitVec.equivFin.toEquiv

theorem number_law (n : Nat) :
    (bitProgram n).law.map (numberEquiv n) =
      (Program.uniform (2^n) (Nat.two_pow_pos n)).law := by
  ext ticket
  rw [PairwiseGenerator.map_equiv_apply,bit_mass,Program.law_uniform,
    uniformLaw_apply,Nat.cast_pow,ENNReal.inv_pow]
  simp only [Nat.cast_ofNat]

def sampler : (n : Nat) → Nat → BitProgram Bool n
  | 0,p => .pure (decide (0 < p))
  | n+1,p =>
    if p = 0 then .pure false
    else if 2^(n+1) ≤ p then .pure true
    else .draw fun bit => sampler n (if bit then p-2^n else min p (2^n))

theorem run_value (n p : Nat) (hp : p ≤ 2^n) (bits : Fin n → Bool) :
    (BitProgram.run (sampler n p) bits).1 = decide (number bits < p) := by
  induction n generalizing p with
  | zero => simp only [sampler,BitProgram.run,number_zero]
  | succ n ih =>
    by_cases hz : p = 0
    · simp only [sampler,hz,↓reduceIte,BitProgram.run,Nat.not_lt_zero,decide_false]
    by_cases hf : 2^(n+1) ≤ p
    · have hlt := number_lt bits
      have hdec : number bits < p := hlt.trans_le hf
      simp only [sampler,hz,hf,↓reduceIte,BitProgram.run,hdec,decide_true]
    have htrue : p-2^n ≤ 2^n := by
      rw [pow_succ] at hp
      omega
    have hnumber := congrArg number (Fin.cons_self_tail bits)
    rw [number_cons] at hnumber
    simp only [sampler,hz,hf,↓reduceIte,BitProgram.run,BitProgram.increment]
    cases hb : bits 0
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [ih _ (Nat.min_le_right _ _) (Fin.tail bits)]
      apply decide_eq_decide.mpr
      have ht := number_lt (Fin.tail bits)
      simp only [hb,Bool.toNat_false,zero_mul,zero_add] at hnumber
      omega
    · simp only [↓reduceIte]
      rw [ih _ htrue (Fin.tail bits)]
      apply decide_eq_decide.mpr
      simp only [hb,Bool.toNat_true,one_mul] at hnumber
      omega

/-- Exact complete Bool law, including both endpoint probabilities. -/
theorem law (n p : Nat) (hp : p ≤ 2^n) :
    (BitProgram.program (sampler n p)).law =
      (FiniteSampling.bernoulli p (2^n) (Nat.two_pow_pos n) hp).law := by
  rw [← BitProgram.value_law]
  have he : (fun bits => (BitProgram.run (sampler n p) bits).1) =
      (fun ticket : Fin (2^n) => decide (ticket.val < p)) ∘ numberEquiv n := by
    funext bits
    exact run_value n p hp bits
  rw [he,← PMF.map_comp]
  change ((bitProgram n).law.map (numberEquiv n)).map
    (fun ticket : Fin (2^n) => decide (ticket.val < p)) = _
  rw [number_law]
  exact (Program.law_map _ _).symm

theorem true_mass (n p : Nat) (hp : p ≤ 2^n) :
    (BitProgram.program (sampler n p)).law true = (p : ENNReal)/(2^n : Nat) := by
  rw [law n p hp]
  exact FiniteSampling.bernoulli_true _ _ _ _

theorem false_mass (n p : Nat) (hp : p ≤ 2^n) :
    (BitProgram.program (sampler n p)).law false = ((2^n-p : Nat) : ENNReal)/(2^n : Nat) := by
  rw [law n p hp]
  exact FiniteSampling.bernoulli_false _ _ _ _

noncomputable def expectedQueries (n p : Nat) : ℝ :=
  (BitProgram.evaluation (sampler n p)).expect (fun result => (result.2 : ℝ))

theorem zero_queries (n : Nat) : expectedQueries n 0 = 0 := by
  cases n <;> simp only [expectedQueries,sampler,↓reduceIte,BitProgram.evaluation,
    Program.expect_pure,Nat.cast_zero]

theorem full_queries (n p : Nat) (hp : 2^n ≤ p) : expectedQueries n p = 0 := by
  cases n with
  | zero => simp only [expectedQueries,sampler,BitProgram.evaluation,Program.expect_pure,Nat.cast_zero]
  | succ n =>
    have hz : p ≠ 0 := by have := Nat.two_pow_pos (n+1); omega
    simp only [expectedQueries,sampler,hz,hp,↓reduceIte,BitProgram.evaluation,
      Program.expect_pure,Nat.cast_zero]

theorem queries_step (n p : Nat) (hz : p ≠ 0) (hf : p < 2^(n+1)) :
    expectedQueries (n+1) p = 1+(expectedQueries n (p-2^n)+expectedQueries n (min p (2^n)))/2 := by
  unfold expectedQueries
  rw [sampler,ite_eq_right hz,ite_eq_right (Nat.not_le.mpr hf),BitProgram.queries_draw]
  simp only [Bool.false_eq_true,↓reduceIte]

/-- Every dyadic Bernoulli probability uses strictly fewer than two fair
bits on average, even when its exact denominator needs 1074 bits. -/
theorem queries_lt_two (n p : Nat) (hp : p ≤ 2^n) : expectedQueries n p < 2 := by
  induction n generalizing p with
  | zero =>
    simp only [expectedQueries,sampler,BitProgram.evaluation,Program.expect_pure,Nat.cast_zero]
    norm_num
  | succ n ih =>
    by_cases hz : p = 0
    · rw [hz,zero_queries]
      norm_num
    by_cases hf : 2^(n+1) ≤ p
    · rw [full_queries _ _ hf]
      norm_num
    rw [queries_step _ _ hz (Nat.lt_of_not_ge hf)]
    by_cases hhalf : p ≤ 2^n
    · rw [Nat.sub_eq_zero_of_le hhalf,zero_queries,Nat.min_eq_left hhalf]
      linarith [ih p hhalf]
    · have ht : p-2^n ≤ 2^n := by rw [pow_succ] at hp; omega
      rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hhalf)),full_queries n (2^n) le_rfl]
      linarith [ih (p-2^n) ht]

/-- Knuth–Yao's entropy interval for this actual early-comparison term. -/
theorem entropy_bounds (n p : Nat) (hp : p ≤ 2^n) :
    BitProgram.entropy (BitProgram.program (sampler n p)).law ≤ expectedQueries n p ∧
      expectedQueries n p < BitProgram.entropy (BitProgram.program (sampler n p)).law+2 := by
  refine ⟨BitProgram.entropy_le_queries _,?_⟩
  have hnonnegative := BitProgram.entropy_nonnegative (BitProgram.program (sampler n p)).law
  linarith [queries_lt_two n p hp]

set_option exponentiation.threshold 2048

def floatSampler (probability : Numeric.IEEEUnit.Code) : BitProgram Bool 1074 :=
  sampler 1074 (Numeric.IEEEUnit.ticks probability.val)

theorem float_ticks_bound (probability : Numeric.IEEEUnit.Code) :
    Numeric.IEEEUnit.ticks probability.val ≤ 2^(1074 : Nat) :=
  Numeric.IEEEUnit.ticks_le_one (by have := probability.isLt; omega)

/-- Probability equals the exact real value decoded from the supplied
binary64 encoding. No rounded division or probability grid is substituted. -/
theorem float_true_probability (probability : Numeric.IEEEUnit.Code) :
    ((BitProgram.program (floatSampler probability)).law true).toReal =
      Numeric.IEEE.real (Numeric.IEEEUnit.native probability) := by
  rw [floatSampler,true_mass _ _ (float_ticks_bound probability),Numeric.IEEEUnit.real_value]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,Numeric.IEEEUnit.value,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat]

theorem float_entropy_bounds (probability : Numeric.IEEEUnit.Code) :
    BitProgram.entropy (BitProgram.program (floatSampler probability)).law ≤
      (BitProgram.evaluation (floatSampler probability)).expect (fun result => (result.2 : ℝ)) ∧
    (BitProgram.evaluation (floatSampler probability)).expect (fun result => (result.2 : ℝ)) <
      BitProgram.entropy (BitProgram.program (floatSampler probability)).law+2 :=
  entropy_bounds 1074 _ (float_ticks_bound probability)

def execute (probability : Numeric.IEEEUnit.Code) := BitProgram.execute (floatSampler probability)

end Stochastic.BitBernoulli
