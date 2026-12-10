-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Notation
public import Stochastic.Sampling.Rejection
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Stochastic.FiniteSampling

open scoped BigOperators ENNReal

theorem uniform_event (n : Nat) (hn : 0 < n) (event : Set (Fin n)) :
    (uniformLaw n hn).toOuterMeasure event = (Nat.card event : ENNReal) / n := by
  classical
  rw [Nat.card_eq_fintype_card, PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, uniformLaw_apply]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [Fintype.card_subtype]

/-- Exact rational Bernoulli sampling, including probabilities zero and one.
The finite sampling semantics is separate from a source supplying the ticket. -/
def bernoulli (successes trials : Nat) (ht : 0 < trials) (_hs : successes ≤ trials) : Program Bool :=
  rand do
    let ticket ← sample[trials]
    return decide (ticket.val < successes)

def prefixEquiv (successes trials : Nat) (hs : successes ≤ trials) :
    {i : Fin trials // i.val < successes} ≃ Fin successes where
  toFun i := ⟨i.val.val, i.property⟩
  invFun i := ⟨⟨i.val, i.isLt.trans_le hs⟩, i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem bernoulli_true (successes trials : Nat) (ht : 0 < trials) (hs : successes ≤ trials) :
    (bernoulli successes trials ht hs).law true = (successes : ENNReal) / trials := by
  change ((Program.uniform trials ht).map (fun i => decide (i.val < successes))).law true = _
  rw [Program.law_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    Program.law_uniform]
  have he : (fun i : Fin trials => decide (i.val < successes)) ⁻¹' {true} =
      {i : Fin trials | i.val < successes} := by ext i; simp
  rw [he, uniform_event]
  change (Nat.card {i : Fin trials // i.val < successes} : ENNReal) / trials = _
  rw [Nat.card_congr (prefixEquiv successes trials hs), Nat.card_fin]

theorem bernoulli_false (successes trials : Nat) (ht : 0 < trials) (hs : successes ≤ trials) :
    (bernoulli successes trials ht hs).law false = ((trials - successes : Nat) : ENNReal) / trials := by
  have h := (bernoulli successes trials ht hs).law.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, bernoulli_true] at h
  have htE : (trials : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have htT : (trials : ENNReal) ≠ ∞ := ENNReal.natCast_ne_top _
  have hadd : ((trials - successes : Nat) : ENNReal) / trials + (successes : ENNReal) / trials = 1 := by
    rw [← ENNReal.add_div, ← Nat.cast_add, Nat.sub_add_cancel hs, ENNReal.div_self htE htT]
  have hsT : (successes : ENNReal) / trials ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) htE
  have hsum : (bernoulli successes trials ht hs).law false +
      (successes : ENNReal) / trials = 1 := by
    simpa only [add_comm] using h
  have hf := ENNReal.eq_sub_of_add_eq hsT hsum
  have hr := ENNReal.eq_sub_of_add_eq hsT hadd
  exact hf.trans hr.symm

/-- A corrected finite-bit contract: normalized dyadic weights need not have
a dyadic probability. Weights one and two give one third. -/
theorem third_not_dyadic (bits numerator : Nat) :
    (numerator : ℚ) / 2^bits ≠ 1/3 := by
  intro h
  have hp : (2 : ℚ)^bits ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : (3 : ℚ) * numerator = 2^bits := by
    apply (div_eq_div_iff hp (by norm_num : (3 : ℚ) ≠ 0)).mp at h
    simpa only [mul_comm, one_mul] using h
  have heN : 3 * numerator = 2^bits := by exact_mod_cast he
  have hd : 3 ∣ (2 : Nat)^bits := heN ▸ dvd_mul_right 3 numerator
  have hprime : Nat.Prime 3 := by decide
  have htwo := hprime.dvd_of_dvd_pow hd
  norm_num at htwo

end Stochastic.FiniteSampling
