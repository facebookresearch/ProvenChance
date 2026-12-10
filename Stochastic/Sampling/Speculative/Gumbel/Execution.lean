-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.PreparedScores
public import Stochastic.Randomness.IndependentWordBlocks
public import Stochastic.Sampling.Speculative.DualKey
@[expose] public section
namespace Stochastic.Speculative
open scoped ENNReal

/-- The proposal and correction use independent complete key buffers of
exactly their required lengths. Gumbel scores are evaluated once; correction
reports its actual cached-bit cost, including exhaustion. -/
def Plan.runGumbelStages {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (left : EntropyVector.Words (n+1)) (right : EntropyVector.Words plan.words) :
    Option (Outcome (n+1)) × Nat :=
  let draft := GumbelMidpoint.execute profile.values left
  BitProgram.fromWords (plan.pair.correction draft plan.fuel) plan.single_word_budget right

def Plan.runGumbelWords {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (words : EntropyVector.Words (n+1+plan.words)) : Option (Outcome (n+1)) × Nat :=
  let keys := IndependentWordBlocks.split (n+1) plan.words words
  plan.runGumbelStages profile keys.1 keys.2

def Plan.gumbelSequential {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) :
    Program (Option (Outcome (n+1)) × Nat) :=
  (GumbelMidpoint.kernel profile.values).bind (fun draft =>
    BitProgram.evaluation (plan.pair.correction draft plan.fuel))

/-- Independent key partition changes neither output, acceptance, exhaustion
nor the complete correction-query-count law of the actual Gumbel program. -/
theorem Plan.runGumbelWords_law {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) :
    (EntropyVector.seedProgram (n+1+plan.words)).law.map (plan.runGumbelWords profile)=
      (plan.gumbelSequential profile).law := by
  unfold Plan.runGumbelWords
  rw [IndependentWordBlocks.bind_law]
  unfold Plan.gumbelSequential
  have same : GumbelMidpoint.kernel profile.values=
      (EntropyVector.seedProgram (n+1)).map (GumbelMidpoint.execute profile.values) := rfl
  rw [same,Program.law_bind,Program.law_map,PMF.bind_map]
  congr 1
  funext left
  exact BitProgram.word_law (plan.pair.correction (GumbelMidpoint.execute profile.values left) plan.fuel)
    plan.single_word_budget

theorem Plan.gumbel_query_bound {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (words : EntropyVector.Words (n+1+plan.words)) : (plan.runGumbelWords profile words).2≤plan.fuel :=
  BitProgram.query_bound _ _

theorem Plan.gumbel_byte_budget {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) :
    (n+1+plan.words)*8≤1201024 := by
  have proposal := profile.entries_limit
  have correction := plan.words_le_128
  omega

def Plan.gumbelRequestedBytes {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) : USize :=
  USize.ofNatLT ((n+1+plan.words)*8)
    ((plan.gumbel_byte_budget profile).trans_lt ((by decide : 1201024<2^32).trans_le USize.le_size))

theorem Plan.gumbel_requested_bytes_exact {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) :
    (plan.gumbelRequestedBytes profile).toNat=(n+1+plan.words)*8 := by
  rw [Plan.gumbelRequestedBytes,USize.toNat_ofNatLT]

def Plan.gumbelFromWholeSource {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (readBytes : USize → IO ByteArray) : IO (Option (Outcome (n+1)) × Nat) := do
  let bytes ← readBytes (plan.gumbelRequestedBytes profile)
  match EntropyVector.decode (n+1+plan.words) bytes with
  | .error reason => throw (IO.userError reason)
  | .ok words => return plan.runGumbelWords profile words

end Stochastic.Speculative
