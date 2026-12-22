-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Optimization.BFloat16.Native
public import Stochastic.Randomness.EntropyVector
@[expose] public section

namespace Stochastic.BFloat16Quadratic
open MeasureTheory
open scoped ENNReal

/-- A UInt64 supplies two independent choice bits under the word law. Both
SGD datum selection and stochastic rounding use those actual low bits. -/
def choice (word : UInt64) : Fin 4 := ⟨word.toNat % 4, Nat.mod_lt _ (by decide)⟩

def residueEquiv : UInt64 ≃ Fin (2^62) × Fin 4 :=
  SplitMix.finEquiv.trans ((finCongr (by decide : UInt64.size = 2^62 * 4)).trans
    (finProdFinEquiv (m := 2^62) (n := 4)).symm)

theorem residueEquiv_choice (word : UInt64) : (residueEquiv word).2 = choice word := rfl

theorem residue_law : SplitMix.seedProgram.law.map residueEquiv =
    ((Program.uniform (2^62) (by decide)).pair (Program.uniform 4 (by decide))).law := by
  apply PMF.ext
  intro pair
  rw [PairwiseGenerator.map_equiv_apply, SplitMix.seed_mass, Program.law_pair_apply,
    Program.law_uniform, Program.law_uniform, uniformLaw_apply, uniformLaw_apply]
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  congr 1
  norm_num [UInt64.size]

theorem choice_law : SplitMix.seedProgram.law.map choice = (Program.uniform 4 (by decide)).law := by
  have law := congrArg (fun law : PMF (Fin (2^62) × Fin 4) => law.map Prod.snd) residue_law
  rw [PMF.map_comp] at law
  change SplitMix.seedProgram.law.map choice = _ at law
  have second : (((Program.uniform (2^62) (by decide)).pair
      (Program.uniform 4 (by decide))).law.map Prod.snd) = (Program.uniform 4 (by decide)).law := by
    simp only [Program.pair, Program.joint, Program.law_bind, PMF.map_bind,
      Program.law_map, PMF.map_comp]
    change ((Program.uniform (2^62) _).law.bind
      (fun _ => (Program.uniform 4 _).law.map id)) = _
    rw [PMF.map_id, PMF.bind_const]
  exact law.trans second

def wordRun (n : Nat) (initial : State) (source : EntropyVector.Words n) : State :=
  run n initial (fun i => choice (source i))

def wordRunBits (n : Nat) (initial : State) (source : EntropyVector.Words n) : UInt16 :=
  bits (wordRun n initial source)

/-- The whole vector of low-bit choices is IID, not merely pairwise
independent. Its law follows from the verified uniform word interpreter. -/
theorem choices_law (n : Nat) :
    (EntropyVector.seedProgram n).law.map (fun source i => choice (source i)) =
      (Program.iid n (Program.uniform 4 (by decide))).law := by
  rw [← Program.law_map, EntropyVector.seedProgram, Program.iid_map]
  apply Program.law_iid_congr
  simpa only [Program.law_map] using choice_law

theorem wordRun_law (n : Nat) (initial : State) :
    (EntropyVector.seedProgram n).law.map (wordRun n initial) = (program n initial).law := by
  change (EntropyVector.seedProgram n).law.map
    (run n initial ∘ (fun source i => choice (source i))) = _
  rw [← PMF.map_comp, choices_law, run_law]

theorem wordRunBits_decode (n : Nat) (initial : State) (source : EntropyVector.Words n) :
    FloatLib.Floats.Formats.BinaryInterchange.Model.toRat?
      (FloatLib.Floats.Formats.BinaryInterchange.Model.ofNatBits
        (fmt := FloatLib.Floats.Formats.BinaryInterchange.FloatFormat.bfloat16)
        (wordRunBits n initial source).toNat) = some (value (wordRun n initial source)) :=
  model_decode _

theorem wordRun_mse_bound (n : Nat) (initial : State) :
    (EntropyVector.seedProgram n).expect (fun source => error (wordRun n initial source)^2) ≤
      (1 / 4 : ℝ)^n * error initial^2 +
        (1 - (1 / 4 : ℝ)^n) * (1025 / 49152) := by
  calc
    _ = ((EntropyVector.seedProgram n).map (wordRun n initial)).expect
        (fun state => error state^2) := (Program.expect_map _ _ _).symm
    _ = (program n initial).expect (fun state => error state^2) := by
      rw [Program.expect_eq_integral, Program.expect_eq_integral, Program.law_map, wordRun_law]
    _ ≤ _ := mse_bound n initial

end Stochastic.BFloat16Quadratic
