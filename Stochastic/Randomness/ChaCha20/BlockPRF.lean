-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.ChaCha20.PRF
@[expose] public section

namespace Stochastic.ChaCha20.BlockPRF
open MeasureTheory

abbrev Counter := Fin (2^32)
abbrev Oracle := Counter → EntropyVector.Words 8

def flatten (oracle : Oracle) (address : Fin WordOracle.domain) : UInt64 :=
  let pair : Counter × Fin 8 := finProdFinEquiv.symm address
  oracle pair.1 pair.2

@[fun_prop] theorem measurable_flatten : Measurable flatten := by
  unfold flatten
  fun_prop

/-- A full 512-bit RFC block reply, with a type-bounded counter. -/
def family (seed : EntropyVector.Words 4) (counter : Counter) : EntropyVector.Words 8 :=
  fun lane => word (block (keyOfWords seed) #v[0, 0, 0] (UInt32.ofNat counter.val)) lane

theorem flatten_family (seed : EntropyVector.Words 4) : flatten (family seed) = WordPRF.family seed := by
  funext address
  rfl

/-- The ideal block PRF experiment samples a random function with independent
full 512-bit replies. Neither the domain nor all replies is allocated natively. -/
noncomputable def ideal : Measure Oracle :=
  Measure.infinitePi (fun _ : Counter => (EntropyVector.seedProgram 8).law.toMeasure)

instance ideal_probability : IsProbabilityMeasure ideal := by
  unfold ideal
  infer_instance

private theorem uncurry_law :
    ideal.map (fun oracle : Oracle => fun pair : Counter × Fin 8 => oracle pair.1 pair.2) =
      Measure.infinitePi (fun _ : Counter × Fin 8 => SplitMix.seedProgram.law.toMeasure) := by
  have inner : (EntropyVector.seedProgram 8).law.toMeasure =
      Measure.infinitePi (fun _ : Fin 8 => SplitMix.seedProgram.law.toMeasure) := by
    rw [EntropyVector.seedProgram, Program.law_iid_toMeasure, Measure.infinitePi_eq_pi]
  rw [ideal, inner]
  exact Measure.infinitePi_map_curry_symm (fun _ : Counter => fun _ : Fin 8 =>
    SplitMix.seedProgram.law.toMeasure)

/-- Extracting lanes from independent full blocks gives exactly the ideal
word random function. Repeated lanes remain the same oracle value. -/
theorem flatten_law : ideal.map flatten = WordOracle.ideal := by
  have composition : flatten =
      (fun values : Counter × Fin 8 → UInt64 => fun address : Fin WordOracle.domain =>
        values (finProdFinEquiv.symm address)) ∘
      (fun oracle : Oracle => fun pair : Counter × Fin 8 => oracle pair.1 pair.2) := rfl
  rw [composition, ← Measure.map_map (by fun_prop) (by fun_prop), uncurry_law]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Counter × Fin 8 => SplitMix.seedProgram.law.toMeasure)
    finProdFinEquiv.symm.injective

/-- Bounded nonadaptive block-PRF security for fixed nonce zero. A closed
word circuit requests a full block for each input instruction and reads its
declared lane. The cost charges every full reply, including repeated requests.
The named assumption is cryptographic; RFC agreement alone does not prove it. -/
def Secure (time queryBudget : Nat) (advantage : ℝ) : Prop :=
  ∀ (registers : Nat) (code : WordCircuit.Code WordOracle.domain registers),
    WordOracle.cost code ≤ time → WordOracle.queries code ≤ queryBudget →
    |(((EntropyVector.seedProgram 4).law.map
      (fun seed => code.run (flatten (family seed)))) true).toReal -
        ideal.real {oracle | code.run (flatten oracle) = true}| ≤ advantage

theorem word_secure (time queryBudget : Nat) (advantage : ℝ)
    (secure : Secure time queryBudget advantage) : WordPRF.Secure time queryBudget advantage := by
  intro registers code cost queries
  have gap := secure registers code cost queries
  have ideal_eq : ideal.real {oracle | code.run (flatten oracle) = true} =
      WordOracle.ideal.real {oracle | code.run oracle = true} := by
    rw [← flatten_law]
    simp only [Measure.real]
    rw [Measure.map_apply (by fun_prop)
      (measurableSet_eq_fun (WordOracle.measurable_run code) measurable_const)]
    rfl
  simpa only [flatten_family, ideal_eq] using gap

theorem stream_secure {W : Nat} (horizon : W ≤ WordOracle.domain)
    (fits : (W+7)/8 ≤ 2^32) (time : Nat) (advantage : ℝ)
    (secure : Secure (8*time) time advantage) : ChaCha20.Secure W fits time advantage :=
  WordPRF.stream_secure horizon fits time advantage (word_secure _ _ _ secure)

end Stochastic.ChaCha20.BlockPRF
