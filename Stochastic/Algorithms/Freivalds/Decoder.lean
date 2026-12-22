-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.FieldWord
public import Stochastic.Algorithms.Freivalds
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open FieldWord
open scoped Classical

theorem splitDigits_first {α : Type} {size : Nat} (width : Nat) (h : size = width*width)
    (equiv : α ≃ Fin size) (value : α) :
    (Seed64.splitDigits width h equiv value).1.val = (equiv value).val / width := rfl

theorem splitDigits_second {α : Type} {size : Nat} (width : Nat) (h : size = width*width)
    (equiv : α ≃ Fin size) (value : α) :
    (Seed64.splitDigits width h equiv value).2.val = (equiv value).val % width := rfl

def mixedWord (word : UInt64) : UInt64 := Generator.mix (word + 0x9e3779b97f4a7c15)

theorem mixedWord_eq (word : UInt64) : SplitMix.outputEquiv 0 word = mixedWord word := by
  exact (SplitMix.at_word word 0).symm

theorem finEquiv_toNat (word : UInt64) : (SplitMix.finEquiv word).val = word.toNat := rfl

theorem digit_first (word : UInt64) :
    (Seed64.digitsEquiv word).1.val = (mixedWord word).toNat / Seed64.digitSize := by
  calc
    _ = (SplitMix.finEquiv (SplitMix.outputEquiv 0 word)).val / Seed64.digitSize :=
      splitDigits_first Seed64.digitSize Seed64.word_size
        ((SplitMix.outputEquiv 0).trans SplitMix.finEquiv) word
    _ = _ := by rw [finEquiv_toNat, mixedWord_eq]

theorem digit_second (word : UInt64) :
    (Seed64.digitsEquiv word).2.val = (mixedWord word).toNat % Seed64.digitSize := by
  calc
    _ = (SplitMix.finEquiv (SplitMix.outputEquiv 0 word)).val % Seed64.digitSize :=
      splitDigits_second Seed64.digitSize Seed64.word_size
        ((SplitMix.outputEquiv 0).trans SplitMix.finEquiv) word
    _ = _ := by rw [finEquiv_toNat, mixedWord_eq]

def admissible (word : UInt64) : Prop :=
  (Seed64.digitsEquiv word).1.val < Seed64.prime ∧
    (Seed64.digitsEquiv word).2.val < Seed64.prime

def decodedVector {N : Nat} (words : EntropyVector.Words N) : Fin N → Field :=
  fun i => ((Seed64.digitsEquiv (words i)).1.val : Field)

theorem finEquiv_value {p : Nat} [NeZero p] (a : Fin p) :
    ZMod.finEquiv p a = (a.val : ZMod p) := by
  have value : (ZMod.finEquiv p a).val = a.val := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p => rfl
  apply ZMod.val_injective
  rw [value]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

theorem extract_admissible (word : UInt64) (pair : Fin Seed64.prime × Fin Seed64.prime)
    (extracted : Seed64.extract word = some pair) : admissible word := by
  have digits := (Seed64.decodeDigits_some_iff Seed64.prime_le_digitSize
    (Seed64.digitsEquiv word) pair).mp extracted
  unfold admissible
  rw [digits]
  exact ⟨pair.1.isLt, pair.2.isLt⟩

theorem decode_admissible {N : Nat} (words : EntropyVector.Words N) (seeds : FieldSeeds.Seeds N)
    (decoded : FieldSeeds.decode words = some seeds) : ∀ i, admissible (words i) := by
  have coordinates := (FieldSeeds.collect_some_iff _ _).mp decoded
  intro i
  exact extract_admissible (words i) (seeds i) (congrFun coordinates i)

theorem decoded_vector {N : Nat} (words : EntropyVector.Words N) (seeds : FieldSeeds.Seeds N)
    (decoded : FieldSeeds.decode words = some seeds) : seedVector seeds = decodedVector words := by
  have coordinates := (FieldSeeds.collect_some_iff _ _).mp decoded
  funext i
  have extracted := congrFun coordinates i
  have digits := (Seed64.decodeDigits_some_iff Seed64.prime_le_digitSize
    (Seed64.digitsEquiv (words i)) (seeds i)).mp extracted
  have first := congrArg (fun pair : Fin Seed64.digitSize × Fin Seed64.digitSize => pair.1.val) digits
  simp only [Fin.val_castLE] at first
  simp only [seedVector, decodedVector, finEquiv_value, first]

theorem decode_exists {N : Nat} (words : EntropyVector.Words N)
    (accepted : ∀ i, admissible (words i)) : ∃ seeds, FieldSeeds.decode words = some seeds := by
  let seeds : FieldSeeds.Seeds N := fun i =>
    (⟨(Seed64.digitsEquiv (words i)).1.val, (accepted i).1⟩,
     ⟨(Seed64.digitsEquiv (words i)).2.val, (accepted i).2⟩)
  refine ⟨seeds, (FieldSeeds.collect_some_iff _ _).mpr ?_⟩
  funext i
  apply (Seed64.decodeDigits_some_iff Seed64.prime_le_digitSize
    (Seed64.digitsEquiv (words i)) (seeds i)).mpr
  exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

theorem seededCheck_eq {N : Nat} (A B C : MatrixN Seed64.prime N) (words : EntropyVector.Words N) :
    seededCheck A B C words =
      if ∀ i, admissible (words i) then some (check A B C (decodedVector words)) else none := by
  classical
  by_cases accepted : ∀ i, admissible (words i)
  · obtain ⟨seeds, decoded⟩ := decode_exists words accepted
    rw [ite_eq_left accepted, seededCheck, decoded, Option.map_some, decoded_vector words seeds decoded]
  · have decoded : FieldSeeds.decode words = none := by
      cases h : FieldSeeds.decode words with
      | none => rfl
      | some seeds => exact (accepted (decode_admissible words seeds h)).elim
    rw [ite_eq_right accepted, seededCheck, decoded, Option.map_none]

theorem seededCheck_some_true_iff {N : Nat} (A B C : MatrixN Seed64.prime N)
    (words : EntropyVector.Words N) :
    seededCheck A B C words = some true ↔
      (∀ i, admissible (words i)) ∧ check A B C (decodedVector words) = true := by
  classical
  rw [seededCheck_eq]
  split <;> simp_all

end Stochastic.Freivalds.Circuit
