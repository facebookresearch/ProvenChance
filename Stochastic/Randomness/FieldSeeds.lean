-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.EntropyVector
public import Stochastic.Randomness.Seed64
public import Stochastic.Randomness.Median

@[expose] public section

/-!
# Fresh field seeds from a joint vector of entropy words

Every block receives its own word. Rejection is an explicit output, charged
to the probability of failure. Conditional on all words being accepted, the
block seeds have exactly the independent uniform law used by amplification.
The source law is a joint law; marginal uniformity of individual words is
insufficient.
-/

namespace Stochastic.FieldSeeds

open MeasureTheory
open scoped BigOperators ENNReal

/-- Direct case analysis avoids Lean 4.36's `Fin.cases` implementation through
`Fin.induction`, which eagerly computes unused induction results. Nested
functional cons cells built with it can make coordinate lookup exponential. -/
def cons {α : Type*} {n : Nat} (head : α) (tail : Fin n → α) (i : Fin (n+1)) : α :=
  match h : i.val with
  | 0 => head
  | j+1 => tail ⟨j, by have hi := i.isLt; omega⟩

theorem cons_eq (α : Type*) (n : Nat) (head : α) (tail : Fin n → α) :
    cons head tail = Fin.cons head tail := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- Collect optional coordinates without replacing any rejected coordinate. -/
def collect {α : Type*} : {n : Nat} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | n + 1, values => (values 0).bind (fun head =>
      (collect (fun i : Fin n => values i.succ)).map (cons head))

theorem collect_some_iff {α : Type*} {n : Nat}
    (values : Fin n → Option α) (output : Fin n → α) :
    collect values = some output ↔ values = fun i => some (output i) := by
  induction n with
  | zero =>
    have he : (Fin.elim0 : Fin 0 → α) = output := funext (fun i => Fin.elim0 i)
    have hv : values = fun i => some (output i) := funext (fun i => Fin.elim0 i)
    simp [collect, he, hv]
  | succ n ih =>
    constructor
    · intro h
      cases hh : values 0 with
      | none => simp [collect, hh] at h
      | some head =>
        cases ht : collect (fun i : Fin n => values i.succ) with
        | none => simp [collect, hh, ht] at h
        | some tail =>
          have he : Fin.cons head tail = output := Option.some.inj (by
            simpa only [collect, hh, Option.bind_some, ht, Option.map_some, cons_eq] using h)
          have hv := ih (fun i : Fin n => values i.succ) tail |>.mp ht
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [← he, Fin.cons_zero] using hh
          · simpa only [← he, Fin.cons_succ] using congrFun hv j
    · intro h
      have hh : values 0 = some (output 0) := congrFun h 0
      have ht : collect (fun i : Fin n => values i.succ) = some (Fin.tail output) :=
        (ih _ _).mpr (funext (fun i => congrFun h i.succ))
      simp only [collect, hh, Option.bind_some, ht, Option.map_some, cons_eq, Fin.cons_self_tail]

abbrev Seeds (n : Nat) := Fin n → Fin Seed64.prime × Fin Seed64.prime

def decode {n : Nat} (words : EntropyVector.Words n) : Option (Seeds n) :=
  collect (fun i => Seed64.extract (words i))

theorem decode_some_iff {n : Nat} (words : EntropyVector.Words n) (seeds : Seeds n) :
    decode words = some seeds ↔
      words = fun i => Seed64.digitsEquiv.symm (Seed64.embed (seeds i)) := by
  rw [decode, collect_some_iff]
  constructor
  · intro h
    funext i
    exact (Seed64.extract_some_iff _ _).mp (congrFun h i)
  · intro h
    funext i
    exact (Seed64.extract_some_iff _ _).mpr (congrFun h i)

def program (n : Nat) : Program (Option (Seeds n)) :=
  (EntropyVector.seedProgram n).map decode

/-- Each successful vector has exactly one preimage in the whole word vector. -/
theorem some_mass (n : Nat) (seeds : Seeds n) :
    (program n).law (some seeds) = ((UInt64.size : ENNReal)⁻¹) ^ n := by
  classical
  simp only [program, Program.law_map, PMF.map_apply,
    eq_comm (a := some seeds), decode_some_iff, tsum_ite_eq, EntropyVector.seed_mass]

noncomputable def successMass (n : Nat) : ENNReal :=
  ((Seed64.prime : ENNReal) * Seed64.prime / UInt64.size) ^ n

/-- Exact normalization identity, including the failure output. -/
theorem failure_add_success (n : Nat) : (program n).law none + successMass n = 1 := by
  have h := (program n).law.tsum_coe
  rw [tsum_fintype, Fintype.sum_option] at h
  simp only [some_mass, Finset.sum_const, nsmul_eq_mul, Fintype.card_pi,
    Fintype.card_prod, Fintype.card_fin, Finset.prod_const, Finset.card_univ] at h
  convert h using 1
  rw [successMass, div_eq_mul_inv, mul_pow, ← Nat.cast_mul, ← Nat.cast_pow]

theorem successMass_le_one (n : Nat) : successMass n ≤ 1 := by
  have h := failure_add_success n
  exact le_trans (le_add_of_nonneg_left (show (0 : ENNReal) ≤ (program n).law none from zero_le)) h.le

theorem successMass_ne_top (n : Nat) : successMass n ≠ ∞ :=
  ne_top_of_le_ne_top (by simp) (successMass_le_one n)

theorem failure_mass (n : Nat) : (program n).law none = 1 - successMass n :=
  ENNReal.eq_sub_of_add_eq (successMass_ne_top n) (failure_add_success n)

theorem successMass_ne_zero (n : Nat) : successMass n ≠ 0 := by
  apply pow_ne_zero
  apply mul_ne_zero
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr Seed64.prime_isPrime.ne_zero)
      (Nat.cast_ne_zero.mpr Seed64.prime_isPrime.ne_zero)
  · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- The whole successful joint law is a scalar multiple of the IID block law. -/
theorem some_mass_scaled (n : Nat) (seeds : Seeds n) :
    (program n).law (some seeds) = successMass n *
      (Program.iid n (PairwiseGenerator.seedProgram (p := Seed64.prime))).law seeds := by
  rw [some_mass, successMass, Program.law_iid_apply]
  simp only [PairwiseGenerator.seed_mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_eq_mul_inv, ← mul_pow]
  congr 1
  let q : ENNReal := Seed64.prime
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Seed64.prime_isPrime.ne_zero
  have hqt : q ≠ ∞ := ENNReal.natCast_ne_top _
  change (UInt64.size : ENNReal)⁻¹ =
    (q * q * (UInt64.size : ENNReal)⁻¹) * (q⁻¹ * q⁻¹)
  calc
    _ = (q * q) * (q * q)⁻¹ * (UInt64.size : ENNReal)⁻¹ := by
      rw [ENNReal.mul_inv_cancel (mul_ne_zero hq hq) (ENNReal.mul_ne_top hqt hqt), one_mul]
    _ = _ := by rw [ENNReal.mul_inv (by simp [hq]) (by simp [hqt])]; ac_rfl

theorem conditional_success_law (n : Nat) (seeds : Seeds n) :
    (program n).law (some seeds) / successMass n =
      (Program.iid n (PairwiseGenerator.seedProgram (p := Seed64.prime))).law seeds := by
  rw [some_mass_scaled, mul_comm]
  exact ENNReal.mul_div_cancel_right (successMass_ne_zero n) (successMass_ne_top n)

/-- Successful events are dominated by the independent uniform field law;
the statement does not renormalize away a rejected seed. -/
theorem supported_event_le (n : Nat) (event : Seeds n → Prop) :
    (EntropyVector.seedProgram n).law.toOuterMeasure
      {words | Seed64.supported event (decode words)} ≤
      (Program.iid n (PairwiseGenerator.seedProgram (p := Seed64.prime))).law.toOuterMeasure
        {seeds | event seeds} := by
  apply Seed64.transfer_supported (EntropyVector.seedProgram n).law (program n).law
    (Program.iid n (PairwiseGenerator.seedProgram (p := Seed64.prime))).law
    decode (Program.law_map _ _).symm
  intro seeds
  rw [some_mass, Program.law_iid_apply]
  simp only [PairwiseGenerator.seed_mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := Seed64.extracted_mass_le
    (⟨0, Seed64.prime_isPrime.pos⟩, ⟨0, Seed64.prime_isPrime.pos⟩)
  rw [Seed64.extracted_mass, PairwiseGenerator.seed_mass] at h
  exact pow_le_pow_left' h n

end Stochastic.FieldSeeds
