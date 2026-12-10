-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEUniform
public import Stochastic.Numeric.IEEEFieldTicks
public import Stochastic.Randomness.BitSegments
public import Stochastic.Statistics.RademacherMoments

@[expose] public section

set_option exponentiation.threshold 2048
-- The all-zero prefix has 1022 recursive queries before its mantissa.
set_option maxRecDepth 4096

/-! A leading-bit binary64 sampler. It reads up to 1022 leading bits, then
52 mantissa bits, and ignores every remaining source bit. Its integer cell
certificate proves the same complete round-down law as the fixed-budget
sampler. `used` counts fair-bit queries; a supplied word vector may contain
additional prefetched bits. -/

namespace Stochastic.IEEEPrefixUniform

open MeasureTheory
open Numeric.IEEEUnit EntropyBits
open scoped BigOperators

structure Draw where
  exponent : Nat
  fraction : Fin significands
  used : Nat
  deriving Repr, DecidableEq

def sample : (n : Nat) → (Fin (52+n) → Bool) → Draw
  | 0, bits => ⟨0,⟨number bits,number_lt bits⟩,52⟩
  | n+1, bits =>
      let tail := Fin.tail bits
      if bits 0 then ⟨n+1,⟨number (firstBits tail),number_lt (firstBits tail)⟩,53⟩
      else
        let output := sample n tail
        ⟨output.exponent,output.fraction,output.used+1⟩

theorem sample_false (n : Nat) :
    sample n (fun _ => false) = ⟨0,⟨0,by with_unfolding_all decide⟩,52+n⟩ := by
  induction n with
  | zero =>
    simp only [sample,number_false]
  | succ n ih =>
    simp only [sample,Bool.false_eq_true,↓reduceIte]
    change (let output := sample n (fun _ => false)
      (⟨output.exponent,output.fraction,output.used+1⟩ : Draw)) = _
    rw [ih]
    rfl

theorem exponent_bound (n : Nat) (bits : Fin (52+n) → Bool) : (sample n bits).exponent ≤ n := by
  induction n with
  | zero => simp only [sample, le_refl]
  | succ n ih =>
      cases hb : bits 0 <;> simp only [sample, hb, Bool.false_eq_true, ↓reduceIte]
      · exact (ih (Fin.tail bits)).trans (Nat.le_succ _)
      · rfl

theorem cost_bound (n : Nat) (bits : Fin (52+n) → Bool) : (sample n bits).used ≤ 52+n := by
  induction n with
  | zero => simp only [sample, Nat.add_zero, le_refl]
  | succ n ih =>
      cases hb : bits 0 <;> simp only [sample, hb, Bool.false_eq_true, ↓reduceIte]
      · have h := ih (Fin.tail bits)
        omega
      · omega

theorem cost_exponent (n : Nat) (bits : Fin (52+n) → Bool) :
    if (sample n bits).exponent = 0 then (sample n bits).used = 52+n
    else (sample n bits).used+(sample n bits).exponent = 53+n := by
  induction n with
  | zero => simp only [sample, ↓reduceIte, Nat.add_zero]
  | succ n ih =>
      cases hb : bits 0 <;> simp only [sample, hb, Bool.false_eq_true, ↓reduceIte]
      · have h := ih (Fin.tail bits)
        split <;> rename_i he
        · rw [ite_eq_left he] at h
          omega
        · rw [ite_eq_right he] at h
          omega
      · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]

theorem number_head_tail {n : Nat} (bits : Fin (n+1) → Bool) :
    number bits = (bits 0).toNat*2^n+number (Fin.tail bits) := by
  calc
    number bits = number (Fin.cons (bits 0) (Fin.tail bits)) := congrArg number (Fin.cons_self_tail bits).symm
    _ = _ := number_cons _ _

theorem sample_cell (n : Nat) (bits : Fin (52+n) → Bool) :
    fieldTicks (sample n bits).exponent (sample n bits).fraction.val ≤ number bits ∧
      number bits < fieldTicks (sample n bits).exponent (sample n bits).fraction.val+
        2^((sample n bits).exponent-1) := by
  induction n with
  | zero => simp only [sample, fieldTicks, ↓reduceIte, Nat.zero_sub, pow_zero]; omega
  | succ n ih =>
      have hnumber := number_head_tail bits
      cases hb : bits 0 <;> simp only [sample, hb, Bool.false_eq_true, ↓reduceIte]
      · simp only [hb, Bool.toNat_false, Nat.zero_mul, Nat.zero_add] at hnumber
        rw [hnumber]
        exact ih (Fin.tail bits)
      · simp only [hb, Bool.toNat_true, Nat.one_mul] at hnumber
        have hpower : (2 : Nat)^(Nat.add 52 n) = 2^52*2^n := Nat.pow_add 2 52 n
        rw [hpower] at hnumber
        have hbounds := number_first_bounds (Fin.tail bits)
        rw [Nat.add_mul, Nat.one_mul] at hbounds
        simp only [fieldTicks, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel, Nat.add_mul, significands]
        constructor <;> omega

def code (bits : Fin 1074 → Bool) : Fin oneCode :=
  let output := sample 1022 bits
  ⟨output.exponent*significands+output.fraction.val, by
    have he := exponent_bound 1022 bits
    change output.exponent ≤ 1022 at he
    have hf := output.fraction.isLt
    change output.fraction.val < 4503599627370496 at hf
    change output.exponent*4503599627370496+output.fraction.val < 4607182418800017408
    omega⟩

def native (source : EntropyVector.Words 17) : Float :=
  Numeric.IEEEUnit.native ((code (takeBits 1074 (by decide) source)).castLE (Nat.le_succ oneCode))

def bitCost (source : EntropyVector.Words 17) : Nat :=
  (sample 1022 (takeBits 1074 (by decide) source)).used

theorem code_cell (bits : Fin 1074 → Bool) :
    ticks (code bits).val ≤ number bits ∧ number bits < ticks ((code bits).val+1) := by
  have h := sample_cell 1022 bits
  let output := sample 1022 bits
  have hf := output.fraction.isLt
  change ticks (output.exponent*significands+output.fraction.val) ≤ number bits ∧
    number bits < ticks (output.exponent*significands+output.fraction.val+1)
  rw [ticks_succ, ticks_fields _ _ hf, fields_code_div _ _ hf]
  exact h

theorem native_code (source : EntropyVector.Words 17) :
    IEEEUniform.downPartition.native (ticketBE 1074 (by decide) source) =
      code (takeBits 1074 (by decide) source) := by
  apply (IEEEUniform.downPartition.native_eq_iff _ _).mpr
  exact code_cell _

theorem finite (source : EntropyVector.Words 17) : (native source).isFinite = true :=
  Numeric.IEEEUnit.finite _

theorem bits (source : EntropyVector.Words 17) :
    (native source).toBits = UInt64.ofNat (code (takeBits 1074 (by decide) source)).val :=
  Numeric.IEEEUnit.native_bits _

theorem bit_budget (source : EntropyVector.Words 17) : bitCost source ≤ 1074 := cost_bound _ _

theorem law :
    ((EntropyVector.seedProgram 17).law.map native).toMeasure =
      Probability.uniformUnit.measure.map IEEEUniform.roundDown := by
  have he : native = fun source => Numeric.IEEEUnit.native
      (IEEEUniform.downCode (ticketBE 1074 (by decide) source)) := by
    funext source
    unfold native IEEEUniform.downCode
    rw [native_code]
  rw [he]
  have ht := (ticketBE_law (n := 17) 1074 (by decide)).trans
    (ticket_law (n := 17) 1074 (by decide)).symm
  have h := congrArg (fun law : PMF (Fin (2^1074)) => law.map
    (fun ticket => Numeric.IEEEUnit.native (IEEEUniform.downCode ticket))) ht
  simp only [PMF.map_comp, Function.comp_def] at h
  rw [h]
  exact IEEEUniform.down_law

/-- Expected fair-bit queries for the actual prefix procedure. The source
contains `52+n` bits, but unused suffix bits do not contribute to this cost. -/
theorem expected_cost (n : Nat) :
    (Program.iid (52+n) Program.coin).expect (fun bits => ((sample n bits).used : ℝ)) =
      54-2/(2^n : ℝ) := by
  induction n with
  | zero => simp only [sample, Program.expect_const, pow_zero, div_one]; norm_num
  | succ n ih =>
      change (Program.iid ((52+n)+1) Program.coin).expect
        (fun bits => ((sample (n+1) bits).used : ℝ)) = 54-2/(2^(n+1) : ℝ)
      rw [Program.iid, Program.expect_bind, Rademacher.coin_expect]
      simp only [Program.expect_map, sample, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true,
        ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [Program.expect_const, Program.expect_add, Program.expect_const, ih, pow_succ]
      field_simp
      ring

end Stochastic.IEEEPrefixUniform
