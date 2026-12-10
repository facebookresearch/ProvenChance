-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.DualKeyBind
public import Stochastic.Sampling.Speculative.DualKey.Budget
@[expose] public section

namespace Stochastic.Speculative
open scoped ENNReal

theorem Plan.single_word_budget {M : Nat} (plan : Plan M) : plan.fuel ≤ plan.words*64 := by
  have h := plan.word_budget
  omega

/-- Draft and correction use disjoint complete entropy vectors. The second
vector is consumed only by the actual correction branch, and the result
reports the sum of the two actual bit counts. -/
def Plan.runDualStages {M : Nat} (plan : Plan M)
    (left right : EntropyVector.Words plan.words) : Option (Outcome M) × Nat :=
  let draft := BitProgram.fromWords (plan.pair.draft.sampler plan.fuel) plan.single_word_budget left
  match draft.1 with
  | none => (none,draft.2)
  | some i =>
      let corrected := BitProgram.fromWords (plan.pair.correction i plan.fuel)
        plan.single_word_budget right
      (corrected.1,draft.2+corrected.2)

def Plan.runDualWords {M : Nat} (plan : Plan M)
    (source : EntropyVector.Words (2*plan.words)) : Option (Outcome M) × Nat :=
  plan.runDualStages (DualPolynomialKeys.split plan.words source 0)
    (DualPolynomialKeys.split plan.words source 1)

/-- The entire optional outcome, including the acceptance flag and exhaustion,
has the same law as the existing sequential DDG sampler. -/
theorem Plan.runDualWords_value_law {M : Nat} (plan : Plan M) :
    (EntropyVector.seedProgram (2*plan.words)).law.map (fun source => (plan.runDualWords source).1) =
      plan.pair.boundedLaw plan.fuel := by
  unfold Plan.runDualWords
  rw [DualPolynomialKeys.bind_law (fun left right => (plan.runDualStages left right).1)]
  unfold Pair.boundedLaw
  rw [plan.pair.program_correct,Program.law_bind,
    ← BitProgram.word_value_law (plan.pair.draft.sampler plan.fuel) plan.single_word_budget,
    PMF.bind_map]
  congr 1
  funext left
  dsimp only [Plan.runDualStages]
  cases h : (BitProgram.fromWords (plan.pair.draft.sampler plan.fuel)
      plan.single_word_budget left).1 with
  | none =>
      simp only [Function.comp_def,h,Program.law_pure]
      exact (PMF.map_const (EntropyVector.seedProgram plan.words).law (none : Option (Outcome M)))
  | some i =>
      simpa only [Function.comp_def,h] using
        (BitProgram.word_value_law (plan.pair.correction i plan.fuel) plan.single_word_budget)

theorem Plan.runDualWords_query_bound {M : Nat} (plan : Plan M)
    (source : EntropyVector.Words (2*plan.words)) : (plan.runDualWords source).2 ≤ plan.fuel+plan.fuel := by
  dsimp only [Plan.runDualWords,Plan.runDualStages]
  have hd := BitProgram.query_bound (plan.pair.draft.sampler plan.fuel)
    (EntropyBits.takeBits plan.fuel plan.single_word_budget (DualPolynomialKeys.split plan.words source 0))
  split
  · exact hd.trans (by omega)
  · rename_i i _
    have hc := BitProgram.query_bound (plan.pair.correction i plan.fuel)
      (EntropyBits.takeBits plan.fuel plan.single_word_budget (DualPolynomialKeys.split plan.words source 1))
    exact Nat.add_le_add hd hc

/-- One bounded complete read supplies both stage vectors; malformed lengths
and reader exceptions remain visible in the underlying checked decoder. -/
def Plan.fromDualWholeSource {M : Nat} (plan : Plan M) (reader : USize → IO ByteArray) :
    IO (Option (Outcome M) × Nat) := do
  let source ← EntropyVector.fromSource reader (2*plan.words)
  return plan.runDualWords source

theorem Plan.dual_words_le_256 {M : Nat} (plan : Plan M) : 2*plan.words ≤ 256 := by
  have h := plan.words_le_128
  omega

end Stochastic.Speculative
