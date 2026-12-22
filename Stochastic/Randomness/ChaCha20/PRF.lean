-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.ChaCha20.Source
public import Stochastic.Randomness.WordCircuit.Oracle
@[expose] public section

namespace Stochastic.ChaCha20.WordPRF
open MeasureTheory

/-- Fixed-nonce ChaCha20 viewed as a 35-bit-addressed word function. The
upper 32 address bits name an RFC block and the lower three name its lane.
The counter is type bounded before conversion to UInt32. -/
def family (seed : EntropyVector.Words 4) (address : Fin WordOracle.domain) : UInt64 :=
  let counter : Fin (2^32) := ⟨address.val / 8, by
    have bound := address.isLt
    change address.val < 34359738368 at bound
    change address.val / 8 < 4294967296
    omega⟩
  word (block (keyOfWords seed) #v[0, 0, 0] (UInt32.ofNat counter.val))
    ⟨address.val % 8, Nat.mod_lt _ (by decide)⟩

theorem prefix_eq {W : Nat} (horizon : W ≤ WordOracle.domain)
    (fits : (W+7)/8 ≤ 2^32) (seed : EntropyVector.Words 4) :
    family seed ∘ Fin.castLE horizon = words seed W fits := by
  funext i
  simp only [family, words, expandCached_eq, expand, Fin.getElem_fin, Vector.getElem_ofFn,
    Function.comp_apply, Fin.val_castLE]

/-- A concrete bounded nonadaptive PRF game. Both sides use the same closed
word-oracle test, with a proved work and query budget. The ideal side is a
random function, rather than a supplied uniform stream hypothesis. Security
of ChaCha20 and the physical key law remain explicitly named assumptions. -/
def Secure (time queryBudget : Nat) (advantage : ℝ) : Prop :=
  ∀ (registers : Nat) (code : WordCircuit.Code WordOracle.domain registers),
    WordOracle.cost code ≤ time → WordOracle.queries code ≤ queryBudget →
    |(((EntropyVector.seedProgram 4).law.map
      (fun seed => code.run (family seed))) true).toReal -
        WordOracle.ideal.real {oracle | code.run oracle = true}| ≤ advantage

theorem actual_acceptance {W R : Nat} (horizon : W ≤ WordOracle.domain)
    (fits : (W+7)/8 ≤ 2^32) (code : WordCircuit.Code W R) :
    (((EntropyVector.seedProgram 4).law.map
      (fun seed => (WordOracle.compile horizon code).run (family seed))) true).toReal =
        ComputationalSource.acceptance (law W fits) code := by
  have test_eq : (fun seed => (WordOracle.compile horizon code).run (family seed)) =
      (fun seed : EntropyVector.Words 4 => code.run (words seed W fits)) := by
    funext seed
    rw [WordOracle.compile_run, prefix_eq horizon fits]
  rw [test_eq]
  simp only [ComputationalSource.acceptance, law, PMF.map_comp, Function.comp_def]

/-- A concrete algorithm can use its exact oracle work/query certificate,
without paying the coarser universal stream-reduction budget. -/
theorem test_bound {W R : Nat} (horizon : W ≤ WordOracle.domain)
    (fits : (W+7)/8 ≤ 2^32) (code : WordCircuit.Code W R)
    (time queryBudget : Nat) (advantage bound : ℝ)
    (secure : Secure time queryBudget advantage)
    (cost : WordOracle.cost (WordOracle.compile horizon code) ≤ time)
    (queries : WordOracle.queries (WordOracle.compile horizon code) ≤ queryBudget)
    (ideal_bound : ComputationalSource.acceptance (EntropyVector.seedProgram W).law code ≤ bound) :
    ComputationalSource.acceptance (law W fits) code ≤ bound + advantage := by
  have gap := secure R (WordOracle.compile horizon code) cost queries
  rw [actual_acceptance horizon fits, WordOracle.ideal_acceptance] at gap
  have direction := le_abs_self (ComputationalSource.acceptance (law W fits) code -
    ComputationalSource.acceptance (EntropyVector.seedProgram W).law code)
  linarith

theorem algorithm_bound {W R : Nat} {α : Type*} (horizon : W ≤ WordOracle.domain)
    (fits : (W+7)/8 ≤ 2^32) (algorithm : EntropyVector.Words W → α) (failure : α → Bool)
    (code : WordCircuit.Code W R)
    (implementation : code.run = fun source => failure (algorithm source))
    (time queryBudget : Nat) (advantage bound : ℝ)
    (secure : Secure time queryBudget advantage)
    (cost : WordOracle.cost (WordOracle.compile horizon code) ≤ time)
    (queries : WordOracle.queries (WordOracle.compile horizon code) ≤ queryBudget)
    (ideal_bound : (((EntropyVector.seedProgram W).law.map
      (fun source => failure (algorithm source))) true).toReal ≤ bound) :
    (((law W fits).map (fun source => failure (algorithm source))) true).toReal ≤ bound + advantage := by
  have checked := test_bound horizon fits code time queryBudget advantage bound secure cost queries
    (by simpa only [ComputationalSource.acceptance, implementation] using ideal_bound)
  simpa only [ComputationalSource.acceptance, implementation] using checked

/-- Oracle compilation preserves the actual failure computation. A bounded
word PRF assumption implies the corresponding bounded-output PRG assumption,
with at most time queries and oracle work at most 8*time. The factor includes
the full eight-word reply for every input instruction, including repetitions. -/
theorem stream_secure {W : Nat} (horizon : W ≤ WordOracle.domain)
    (fits : (W+7)/8 ≤ 2^32) (time : Nat) (advantage : ℝ)
    (secure : Secure (8*time) time advantage) : ChaCha20.Secure W fits time advantage := by
  intro registers code bounded
  have budget := WordOracle.compile_budget horizon code time bounded
  have gap := secure registers (WordOracle.compile horizon code) budget.1 budget.2
  rw [actual_acceptance horizon fits, WordOracle.ideal_acceptance] at gap
  exact gap

end Stochastic.ChaCha20.WordPRF
