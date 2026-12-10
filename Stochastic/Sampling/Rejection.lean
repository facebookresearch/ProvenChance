-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Law
public import Stochastic.Runtime
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Stochastic.Rejection

open MeasureTheory
open scoped BigOperators ENNReal

/-- The same prefix acceptance rule used by `Generator.sampleFin`. -/
def decode (words bound : Nat) (hb : 0 < bound) (word : Fin words) : Option (Fin bound) :=
  if word.val < (words / bound) * bound then
    some ⟨word.val % bound, Nat.mod_lt _ hb⟩
  else none

private def representatives (words bound : Nat) (hb : 0 < bound) (i : Fin bound) :
    {w : Fin words // w.val < (words / bound)*bound ∧ w.val % bound = i.val} ≃
      Fin (words / bound) where
  toFun w := ⟨w.val.val / bound, (Nat.div_lt_iff_lt_mul hb).mpr w.property.1⟩
  invFun k := by
    have hk : k.val*bound + i.val < (words / bound)*bound := calc
      _ < k.val*bound + bound := Nat.add_lt_add_left i.isLt _
      _ = (k.val+1)*bound := by ring
      _ ≤ (words / bound)*bound := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.isLt)
    exact ⟨⟨k.val*bound + i.val, hk.trans_le (Nat.div_mul_le_self words bound)⟩,
      hk, by simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]⟩
  left_inv w := by
    apply Subtype.ext
    apply Fin.ext
    change (w.val.val / bound)*bound + i.val = w.val.val
    calc
      _ = (w.val.val / bound)*bound + w.val.val % bound :=
        congrArg (fun k => (w.val.val / bound)*bound + k) w.property.2.symm
      _ = w.val.val := by simpa [Nat.mul_comm] using Nat.div_add_mod w.val.val bound
  right_inv k := by
    apply Fin.ext
    change (k.val*bound + i.val) / bound = k.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt i.isLt, Nat.zero_add]

private theorem uniform_event (words : Nat) (hw : 0 < words) (s : Set (Fin words)) :
    (uniformLaw words hw).toOuterMeasure s =
      (Nat.card s : ENNReal) / words := by
  classical
  rw [Nat.card_eq_fintype_card]
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, uniformLaw_apply]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [Fintype.card_subtype]

def one (words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound) : Program (Option (Fin bound)) :=
  (Program.uniform words hw).map (decode words bound hb)

/-- All successful residues have exactly the same mass. -/
theorem one_some (words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound) (i : Fin bound) :
    (one words hw bound hb).law (some i) = ((words / bound : Nat) : ENNReal) / words := by
  have hpre : decode words bound hb ⁻¹' {some i} =
      {w : Fin words | w.val < (words / bound)*bound ∧ w.val % bound = i.val} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, decode]
    split <;> simp_all [Fin.ext_iff]
  rw [one, Program.law_map, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, Program.law_uniform, hpre, uniform_event]
  change (Nat.card {w : Fin words // w.val < (words / bound)*bound ∧ w.val % bound = i.val} :
    ENNReal) / words = _
  rw [Nat.card_congr (representatives words bound hb i), Nat.card_fin]

private def accepted (words bound : Nat) :
    {w : Fin words // w.val < (words / bound)*bound} ≃ Fin ((words / bound)*bound) where
  toFun w := ⟨w.val.val, w.property⟩
  invFun w := ⟨⟨w.val, w.isLt.trans_le (Nat.div_mul_le_self words bound)⟩, w.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem one_none (words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound) :
    (one words hw bound hb).law none = ((words % bound : Nat) : ENNReal) / words := by
  have hpre : decode words bound hb ⁻¹' {none} =
      {w : Fin words | ¬w.val < (words / bound)*bound} := by
    ext w
    simp [decode]
  rw [one, Program.law_map, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, Program.law_uniform, hpre, uniform_event]
  change (Nat.card {w : Fin words // ¬w.val < (words / bound)*bound} : ENNReal) / words = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, Nat.card_congr (accepted words bound), Nat.card_fin]
  have hrem : words - (words / bound)*bound = words % bound := by
    have h : (words / bound)*bound + words % bound = words :=
      by simpa [Nat.mul_comm] using Nat.div_add_mod words bound
    omega
  rw [hrem]

/-- Independent word attempts with the runtime's explicit finite budget. -/
def bounded (fuel words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound) :
    Program (Option (Fin bound)) :=
  match fuel with
  | 0 => .pure none
  | fuel+1 => (one words hw bound hb).bind (fun result =>
      match result with
      | none => bounded fuel words hw bound hb
      | some i => .pure (some i))

theorem bounded_succ (fuel words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound)
    (value : Option (Fin bound)) :
    (bounded (fuel+1) words hw bound hb).law value =
      (one words hw bound hb).law none * (bounded fuel words hw bound hb).law value +
        match value with
        | none => 0
        | some i => (one words hw bound hb).law (some i) := by
  rw [bounded, Program.law_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
  cases value <;> simp [Program.law_pure, PMF.pure_apply]

/-- Exhaustion is exactly a geometric tail under independent uniform words. -/
theorem bounded_failure (fuel words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound) :
    (bounded fuel words hw bound hb).law none =
      (((words % bound : Nat) : ENNReal) / words)^fuel := by
  induction fuel with
  | zero => simp [bounded]
  | succ fuel ih => rw [bounded_succ, one_none, ih]; simp [pow_succ, mul_comm]

/-- Conditioning on a successful attempt does not favor any residue. -/
theorem bounded_success_equal (fuel words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound)
    (i j : Fin bound) :
    (bounded fuel words hw bound hb).law (some i) = (bounded fuel words hw bound hb).law (some j) := by
  induction fuel with
  | zero => simp [bounded]
  | succ fuel ih =>
    rw [bounded_succ, bounded_succ]
    simp only [one_some, ih]

noncomputable def successMass (fuel words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound) :
    ENNReal := ∑ i : Fin bound, (bounded fuel words hw bound hb).law (some i)

theorem successMass_pos (fuel words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound)
    (hf : 0 < fuel) (hbound : bound ≤ words) : 0 < successMass fuel words hw bound hb := by
  obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  let i : Fin bound := ⟨0, hb⟩
  have hq : 0 < words / bound := by
    have hm := Nat.mod_lt words hb
    have hd := Nat.div_add_mod words bound
    by_contra h
    have hz : words / bound = 0 := Nat.eq_zero_of_not_pos h
    rw [hz, mul_zero, zero_add] at hd
    omega
  have hone : 0 < (one words hw bound hb).law (some i) := by
    rw [one_some, div_eq_mul_inv]
    exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr hq.ne')
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top words))
  have hstep : (one words hw bound hb).law (some i) ≤
      (bounded (fuel+1) words hw bound hb).law (some i) := by
    rw [bounded_succ]
    exact le_add_of_nonneg_left bot_le
  have hsum : (bounded (fuel+1) words hw bound hb).law (some i) ≤
      successMass (fuel+1) words hw bound hb :=
    by
      unfold successMass
      exact Finset.single_le_sum
        (f := fun j : Fin bound => (bounded (fuel+1) words hw bound hb).law (some j))
        (fun _ _ => (bot_le : (0 : ENNReal) ≤ _)) (Finset.mem_univ i)
  exact hone.trans_le (hstep.trans hsum)

theorem conditional_success_uniform (fuel words : Nat) (hw : 0 < words)
    (bound : Nat) (hb : 0 < bound) (hs : successMass fuel words hw bound hb ≠ 0) (i : Fin bound) :
    (bounded fuel words hw bound hb).law (some i) / successMass fuel words hw bound hb =
      (bound : ENNReal)⁻¹ := by
  have heq : successMass fuel words hw bound hb =
      (bound : ENNReal) * (bounded fuel words hw bound hb).law (some i) := by
    unfold successMass
    simp_rw [bounded_success_equal fuel words hw bound hb _ i]
    simp
  have hc : (bounded fuel words hw bound hb).law (some i) ≠ 0 := by
    intro h
    apply hs
    rw [heq, h, mul_zero]
  have htop := (bounded fuel words hw bound hb).law.apply_ne_top (some i)
  rw [heq, div_eq_mul_inv, ENNReal.mul_inv (Or.inr htop) (Or.inr hc), mul_left_comm,
    ENNReal.mul_inv_cancel hc htop, mul_one]

theorem conditional_success_uniform_supported (fuel words : Nat) (hw : 0 < words)
    (bound : Nat) (hb : 0 < bound) (hf : 0 < fuel) (hbound : bound ≤ words) (i : Fin bound) :
    (bounded fuel words hw bound hb).law (some i) / successMass fuel words hw bound hb =
      (bound : ENNReal)⁻¹ :=
  conditional_success_uniform fuel words hw bound hb
    (ne_of_gt (successMass_pos fuel words hw bound hb hf hbound)) i

theorem remainder_half (words bound : Nat) (hb : 0 < bound) (hbound : bound ≤ words) :
    2*(words % bound) ≤ words := by
  by_cases h : bound ≤ words / 2
  · have hr := Nat.mod_lt words hb
    omega
  · have hw : words < 2*bound := by omega
    have hq : words / bound = 1 :=
      Nat.div_eq_of_lt_le (by simpa using hbound) (by simpa [two_mul] using hw)
    have hmod := Nat.div_add_mod words bound
    rw [hq] at hmod
    omega

/-- The worst supported rejection probability per word is at most one half. -/
theorem failure_half (fuel words : Nat) (hw : 0 < words) (bound : Nat)
    (hb : 0 < bound) (hbound : bound ≤ words) :
    (bounded fuel words hw bound hb).law none ≤ (1 / 2 : ENNReal)^fuel := by
  rw [bounded_failure]
  have hbase : ((words % bound : Nat) : ENNReal) / words ≤ 1 / 2 := by
    have h := remainder_half words bound hb hbound
    have hcast : (2 : ℝ) * ((words % bound : Nat) : ℝ) ≤ (words : ℝ) :=
      by exact_mod_cast h
    have hwR : (0 : ℝ) < words := by exact_mod_cast hw
    have hreal : ((words % bound : Nat) : ℝ) / words ≤ 1 / 2 :=
      (div_le_iff₀ hwR).mpr (by linarith)
    have he : ENNReal.ofReal (((words % bound : Nat) : ℝ) / words) =
        ((words % bound : Nat) : ENNReal) / words := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos hwR]
      simp [div_eq_mul_inv]
    have hh : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [← he, ← hh]
    exact ENNReal.ofReal_le_ofReal hreal
  induction fuel with
  | zero => simp
  | succ fuel ih => simpa only [pow_succ] using mul_le_mul' ih hbase

end Stochastic.Rejection
