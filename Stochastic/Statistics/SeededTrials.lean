-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.ClopperPearson
public import Stochastic.Randomness.EntropyVector

@[expose] public section

/-! Statistical certification of native seeded algorithms. Each trial gets
its own complete word block. The reference count law is derived from the
actual block codec and the supplied algorithm; source rejection may be
included in the Boolean failure predicate. -/

namespace Stochastic.SeededTrials

open MeasureTheory
open scoped BigOperators ENNReal

def blockEquiv (trials width : Nat) :
    EntropyVector.Words (trials*width) ≃ (Fin trials → EntropyVector.Words width) where
  toFun source trial word := source (finProdFinEquiv (trial,word))
  invFun blocks position :=
    let pair := finProdFinEquiv.symm position
    blocks pair.1 pair.2
  left_inv source := by
    funext position
    exact congrArg source (finProdFinEquiv.apply_symm_apply position)
  right_inv blocks := by
    funext trial word
    simp only [Equiv.symm_apply_apply]

theorem block_law (trials width : Nat) :
    (EntropyVector.seedProgram (trials*width)).law.map (blockEquiv trials width) =
      (Program.iid trials (EntropyVector.seedProgram width)).law := by
  ext blocks
  rw [PairwiseGenerator.map_equiv_apply]
  simp only [EntropyVector.seed_mass, Program.law_iid_apply, EntropyVector.seed_mass,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm width trials]

/-- The native count visits the supplied vector once. Its finite type
records the count bound, without a runtime fallback for invalid counts. -/
def count {n : Nat} (values : Fin n → Bool) : Fin (n+1) :=
  ⟨∑ i, (values i).toNat, by
    have h : (∑ i, (values i).toNat) ≤ ∑ _ : Fin n, (1 : Nat) :=
      Finset.sum_le_sum (fun i _ => Bool.toNat_le _)
    simpa using Nat.lt_succ_of_le h⟩

theorem count_cons {n : Nat} (bit : Bool) (values : Fin n → Bool) :
    count (Fin.cons bit values) = if bit then (count values).succ else (count values).castSucc := by
  apply Fin.ext
  cases bit <;> simp [count, Fin.sum_univ_succ, Nat.add_comm]

theorem iid_count (n : Nat) (trial : Program Bool) :
    (Program.iid n trial).map count = BinomialTrials.program n trial := by
  induction n with
  | zero => simp [Program.iid, BinomialTrials.program, count]
  | succ n ih =>
      rw [Program.iid, Program.map_bind, BinomialTrials.program]
      congr 1
      funext bit
      rw [Program.map_comp]
      have he : count ∘ Fin.cons bit =
          (fun result : Fin (n+1) => if bit then result.succ else result.castSucc) ∘ count := by
        funext values
        exact count_cons bit values
      rw [he, ← Program.map_comp, ih]

def referenceTrial (width : Nat) (algorithm : EntropyVector.Words width → Bool) : Program Bool :=
  (EntropyVector.seedProgram width).map algorithm

def nativeCount (trials width : Nat) (algorithm : EntropyVector.Words width → Bool)
    (source : EntropyVector.Words (trials*width)) : Fin (trials+1) :=
  count (fun trial => algorithm (blockEquiv trials width source trial))

theorem count_law (trials width : Nat) (algorithm : EntropyVector.Words width → Bool) :
    (EntropyVector.seedProgram (trials*width)).law.map (nativeCount trials width algorithm) =
      (BinomialTrials.program trials (referenceTrial width algorithm)).law := by
  unfold nativeCount
  have h := congrArg (fun law : PMF (Fin trials → EntropyVector.Words width) =>
    law.map (fun blocks => count (fun i => algorithm (blocks i)))) (block_law trials width)
  have hi := congrArg (fun p : Program (Fin trials → Bool) => p.law.map count)
    (Program.iid_map trials (EntropyVector.seedProgram width) algorithm)
  simp only [Program.law_map, PMF.map_comp, Function.comp_def] at hi
  rw [hi] at h
  have ht := congrArg Program.law (iid_count trials (referenceTrial width algorithm))
  rw [Program.law_map] at ht
  rw [show (Program.iid trials ((EntropyVector.seedProgram width).map algorithm)).law.map count =
    (BinomialTrials.program trials (referenceTrial width algorithm)).law from ht] at h
  simpa only [PMF.map_comp, Function.comp_def] using h

def accepts (trials width : Nat) (algorithm : EntropyVector.Words width → Bool)
    (level epsilon : ℚ) (fuel : Nat) (source : EntropyVector.Words (trials*width)) : Bool :=
  ClopperPearson.accepts trials (nativeCount trials width algorithm source).val level epsilon fuel

/-- End-to-end false-certification control under the whole joint word law.
The program's failure probability is defined by executing its own seed map.
No independent-trial law is supplied as a premise. -/
theorem false_certification (trials width : Nat) (algorithm : EntropyVector.Words width → Bool)
    (level epsilon : ℚ) (fuel : Nat) (hlevel : 0 < level) (hlevel1 : level < 1) :
    (EntropyVector.seedProgram (trials*width)).law.toOuterMeasure {source |
      accepts trials width algorithm level epsilon fuel source = true ∧
        (epsilon : ℝ) < BinomialTrials.probability (referenceTrial width algorithm)} ≤
      ENNReal.ofReal (level : ℝ) := by
  have hc := ClopperPearson.false_certification trials (referenceTrial width algorithm)
    level epsilon fuel hlevel hlevel1
  have he := ENNReal.ofReal_le_ofReal hc
  unfold Measure.real at he
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete)] at he
  have hm := count_law trials width algorithm
  have hmap := congrArg (fun law : PMF (Fin (trials+1)) => law.toOuterMeasure {score |
    ClopperPearson.accepts trials score.val level epsilon fuel = true ∧
      (epsilon : ℝ) < BinomialTrials.probability (referenceTrial width algorithm)}) hm
  rw [PMF.toOuterMeasure_map_apply] at hmap
  rw [← hmap] at he
  simpa only [Set.preimage_ofPred_eq, accepts] using he

/-- A quantified nonideal joint source law transfers through the actual
native test. It charges both likelihood inflation and source slack. -/
theorem source_false_certification (trials width : Nat)
    (algorithm : EntropyVector.Words width → Bool) (level epsilon : ℚ) (fuel : Nat)
    (hlevel : 0 < level) (hlevel1 : level < 1)
    (source : PMF (EntropyVector.Words (trials*width))) (scale slack : ℝ≥0∞)
    (hsource : LawApproximation source (EntropyVector.seedProgram (trials*width)).law scale slack) :
    source.toOuterMeasure {words | accepts trials width algorithm level epsilon fuel words = true ∧
      (epsilon : ℝ) < BinomialTrials.probability (referenceTrial width algorithm)} ≤
      min 1 (scale*ENNReal.ofReal (level : ℝ)+slack) :=
  hsource.transfer _ (false_certification trials width algorithm level epsilon fuel hlevel hlevel1)

end Stochastic.SeededTrials
