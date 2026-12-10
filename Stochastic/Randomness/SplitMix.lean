-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Bitwise
public import Stochastic.Randomness.Pairwise

@[expose] public section

namespace Stochastic.SplitMix

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

instance : MeasurableSpace UInt64 := ⊤
instance : DiscreteMeasurableSpace UInt64 := ⟨fun _ => trivial⟩

theorem first_inverse :
    0xbf58476d1ce4e5b9#64 * 0x96de1b173f119089#64 = 1#64 := by decide

theorem second_inverse :
    0x94d049bb133111eb#64 * 0x319642b2d24d8ec3#64 = 1#64 := by decide

/-- The inverse is executable, and the forward function is exactly the
runtime mixer, including wrapping arithmetic and the UInt64 shift convention. -/
def mixEquiv : UInt64 ≃ UInt64 :=
  Bitwise.wordEquiv.trans
    (((Bitwise.xorRight 64 30 (by omega)).trans
      (Bitwise.multiply 64 _ _ first_inverse)).trans
      (((Bitwise.xorRight 64 27 (by omega)).trans
        (Bitwise.multiply 64 _ _ second_inverse)).trans
        ((Bitwise.xorRight 64 31 (by omega)).trans Bitwise.wordEquiv.symm)))

@[simp] theorem mixEquiv_apply (word : UInt64) : mixEquiv word = Generator.mix word := rfl

theorem mix_bijective : Function.Bijective Generator.mix := mixEquiv.bijective

def advanceEquiv : UInt64 ≃ UInt64 where
  toFun seed := seed + 0x9e3779b97f4a7c15
  invFun seed := seed - 0x9e3779b97f4a7c15
  left_inv seed := UInt64.add_sub_cancel seed _
  right_inv seed := UInt64.sub_add_cancel seed _

/-- Zero-based chronological word index, with the corresponding state after
the draw. The returned state is usable by the existing runtime unchanged. -/
def wordAt (seed : UInt64) : Nat → UInt64 × Generator
  | 0 => Generator.next ⟨seed⟩
  | n+1 => Generator.next (wordAt seed n).2

def stateEquiv : Nat → UInt64 ≃ UInt64
  | 0 => advanceEquiv
  | n+1 => (stateEquiv n).trans advanceEquiv

def outputEquiv (n : Nat) : UInt64 ≃ UInt64 := (stateEquiv n).trans mixEquiv

theorem at_state (seed : UInt64) (n : Nat) : (wordAt seed n).2.state = stateEquiv n seed := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (wordAt seed n).2.state + _ = stateEquiv n seed + _
      rw [ih]

theorem at_word (seed : UInt64) (n : Nat) : (wordAt seed n).1 = outputEquiv n seed := by
  cases n with
  | zero => rfl
  | succ n =>
      change Generator.mix ((wordAt seed n).2.state + _) = Generator.mix (stateEquiv n seed + _)
      rw [at_state]

theorem at_mixed_state (seed : UInt64) (n : Nat) :
    (wordAt seed n).1 = Generator.mix (wordAt seed n).2.state := by
  cases n <;> rfl

/-- Consecutive full words are always distinct. Uniform word marginals
therefore do not justify replacing the actual stream with independent words. -/
theorem consecutive_words_ne (seed : UInt64) (n : Nat) :
    (wordAt seed n).1 ≠ (wordAt seed (n+1)).1 := by
  intro h
  rw [at_mixed_state seed n] at h
  change Generator.mix (wordAt seed n).2.state =
    Generator.mix ((wordAt seed n).2.state+0x9e3779b97f4a7c15) at h
  have hs := mix_bijective.injective h
  have hc := congrArg (fun state => state-(wordAt seed n).2.state) hs
  rw [UInt64.sub_self, UInt64.add_comm, UInt64.add_sub_cancel] at hc
  exact (by decide : (0 : UInt64) ≠ 0x9e3779b97f4a7c15) hc

def finEquiv : UInt64 ≃ Fin UInt64.size where
  toFun := UInt64.toFin
  invFun := UInt64.ofFin
  left_inv x := by cases x; rfl
  right_inv _ := rfl

def seedProgram : Program UInt64 :=
  (Program.uniform UInt64.size (by decide)).map finEquiv.symm

@[simp] theorem seed_mass (seed : UInt64) : seedProgram.law seed = (UInt64.size : ENNReal)⁻¹ := by
  simp only [seedProgram, Program.law_map, PairwiseGenerator.map_equiv_apply,
    Program.law_uniform, uniformLaw_apply]

theorem permutation_law (e : UInt64 ≃ UInt64) : seedProgram.law.map e = seedProgram.law := by
  ext word
  rw [PairwiseGenerator.map_equiv_apply, seed_mass, seed_mass]

/-- Every chronological word has the uniform 64-bit law under the stated
uniform seed law. This theorem does not replace the joint stream by IID words. -/
theorem word_law (n : Nat) : seedProgram.law.map (fun seed => (wordAt seed n).1) = seedProgram.law := by
  have hf : (fun seed => (wordAt seed n).1) = outputEquiv n := funext (fun seed => at_word seed n)
  rw [hf]
  exact permutation_law (outputEquiv n)

theorem state_law (n : Nat) :
    seedProgram.law.map (fun seed => (wordAt seed n).2.state) = seedProgram.law := by
  have hf : (fun seed => (wordAt seed n).2.state) = stateEquiv n := funext (fun seed => at_state seed n)
  rw [hf]
  exact permutation_law (stateEquiv n)

end Stochastic.SplitMix
