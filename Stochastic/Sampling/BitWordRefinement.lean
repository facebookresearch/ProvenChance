-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitBufferRefinement

@[expose] public section

/-! Buffered execution and the complete finite-word law agree. The word tape
may have any continuation after the supplied vector: the budget proves that
the computation never reads it. No fallback word or additional entropy law is
introduced to complete that continuation. -/

namespace Stochastic.BitProgram

theorem word_value_law {α : Type} {w n : Nat} (p : BitProgram α n) (hn : n ≤ w*64) :
    (EntropyVector.seedProgram w).law.map (fun words => (fromWords p hn words).1) =
      (program p).law := by
  have h := congrArg (fun law : PMF (α × Nat) => law.map Prod.fst) (word_law p hn)
  simpa only [PMF.map_comp,Function.comp_def,program,Program.law_map] using h

theorem word_equiv_bit (word : UInt64) (i : Fin 64) :
    EntropyBits.wordEquiv word i = word.toBitVec.getLsbD i.val := by
  with_unfolding_all rfl

theorem tapeBits_agree {w n : Nat} (words : EntropyVector.Words w)
    (hn : n ≤ w*64) (source : Nat → UInt64)
    (hagrees : ∀ i : Fin w, source i.val = words i) :
    tapeBits source 0 n = EntropyBits.takeBits n hn words := by
  funext i
  have hi : i.val/64 < w := by have := i.isLt; omega
  let row : Fin w := ⟨i.val/64,hi⟩
  let bit : Fin 64 := ⟨i.val%64,Nat.mod_lt _ (by decide)⟩
  have hposition : Fin.castLE hn i = finProdFinEquiv (row,bit) := by
    apply Fin.ext
    change i.val = i.val%64+64*(i.val/64)
    exact (Nat.mod_add_div i.val 64).symm
  simp only [tapeBits,tapeBitAt,Nat.zero_add]
  with_unfolding_all
    change (source (i.val/64)).toBitVec.getLsbD (i.val%64) =
      EntropyBits.wordEquiv (words (finProdFinEquiv.symm (Fin.castLE hn i)).1)
        (finProdFinEquiv.symm (Fin.castLE hn i)).2
  rw [hposition,Equiv.symm_apply_apply,word_equiv_bit,← hagrees row]

theorem interpret_words {α : Type} {w n : Nat} (p : BitProgram α n)
    (hn : n ≤ w*64) (words : EntropyVector.Words w) (source : Nat → UInt64)
    (hagrees : ∀ i : Fin w, source i.val = words i) :
    (interpret (tapeBit source) p {} 0).1.1 = fromWords p hn words := by
  have h := interpret_tape p source 0
  rw [tapeState_zero] at h
  rw [h,tapeBits_agree words hn source hagrees]
  rfl

theorem interpret_words_requests {α : Type} {w n : Nat} (p : BitProgram α n)
    (hn : n ≤ w*64) (source : Nat → UInt64) :
    (interpret (tapeBit source) p {} 0).1.2.requests ≤ w := by
  exact (interpret_tape_budget p source).trans (by omega)

theorem interpret_words_law {α : Type} {w n : Nat} (p : BitProgram α n)
    (hn : n ≤ w*64) (source : EntropyVector.Words w → Nat → UInt64)
    (hagrees : ∀ words (i : Fin w), source words i.val = words i) :
    (EntropyVector.seedProgram w).law.map
      (fun words => (interpret (tapeBit (source words)) p {} 0).1.1) = (evaluation p).law := by
  simp_rw [interpret_words p hn _ _ (hagrees _)]
  exact word_law p hn

end Stochastic.BitProgram
