-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Robust.Bits
public import Stochastic.Watermark.Robust.Choice
public import Stochastic.Randomness.PolynomialBlocks
@[expose] public section

namespace Stochastic.WatermarkRobust
open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev Token := Fin BinaryGenerator.cardinal

/-- Eight consecutive registered token identifiers are offered at each
writer position. Blocks are disjoint and fixed before sampling the key. -/
def point {N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (position : Fin N) (candidate : Fin 8) : Token :=
  Fin.castLE horizon (finProdFinEquiv (position, candidate))

def blockBits (key : EntropyVector.Words 4) : Fin 8 → Bool :=
  fun i => RademacherFamily.select (BinaryGenerator.wordEquiv 4 key i)

def marked (key : EntropyVector.Words 4) : Bool := anyBit (blockBits key)

@[fun_prop] theorem measurable_marked : Measurable marked := by
  let : Finite (EntropyVector.Words 4) := PolynomialBlocks.finite_words 4
  exact measurable_of_finite _

theorem marked_mean : (EntropyVector.seedProgram 4).expect
    (fun key => FiniteBernoulli.realValue (marked key)) = 255/256 := by
  calc
    _ = ((EntropyVector.seedProgram 4).map blockBits).expect
        (fun bits => FiniteBernoulli.realValue (anyBit bits)) := (Program.expect_map _ _ _).symm
    _ = (Program.iid 8 Program.coin).expect
        (fun bits => FiniteBernoulli.realValue (anyBit bits)) := by
      rw [Program.expect_eq_integral, Program.law_map]
      change (∫ bits, FiniteBernoulli.realValue (anyBit bits)
        ∂((EntropyVector.seedProgram 4).law.map
          (fun key i => RademacherFamily.select (BinaryGenerator.wordEquiv 4 key i))).toMeasure) = _
      rw [coefficient_bits_law, ← Program.expect_eq_integral]
    _ = 255/256 := by rw [anyBit_mean]; norm_num

theorem block_bit {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) (position : Fin N) (candidate : Fin 8) :
    blockBits (PolynomialBlocks.blocks N 4 horizon key position) candidate =
      bit key (point horizon position candidate) := by
  unfold blockBits PolynomialBlocks.blocks PolynomialBlocks.decodeEquiv
  simp only [Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.apply_symm_apply]
  rfl

/-- Materialize the eight candidate bits once per position. Native execution
uses the same polynomial words and selects an actual registered token. -/
def write {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) : List Token :=
  let coefficients := PolynomialBlocks.coefficients W key
  List.ofFn fun position : Fin N =>
    let localKey := PolynomialBlocks.cachedBlocks N 4 horizon coefficients position
    let candidates : Vector Bool 8 := Vector.ofFn (blockBits localKey)
    point horizon position (choose (fun candidate => candidates[candidate.val]))

theorem write_eq {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) :
    write horizon key = List.ofFn (fun position : Fin N =>
      point horizon position (choose (blockBits (PolynomialBlocks.blocks N 4 horizon key position)))) := by
  simp only [write, PolynomialBlocks.cachedBlocks_eq, Vector.getElem_ofFn]

theorem point_position {N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (position : Fin N) (candidate : Fin 8) : (point horizon position candidate).val / 8 = position.val := by
  change (candidate.val + 8 * position.val) / 8 = position.val
  have bounded := candidate.isLt
  omega

theorem write_distinct {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) : (write horizon key).Nodup := by
  rw [write_eq, List.nodup_ofFn]
  intro left right same
  apply Fin.ext
  have divided := congrArg (fun token : Token => token.val / 8) same
  simpa only [point_position] using divided

theorem write_length {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) : (write horizon key).length = N := by
  simp only [write, List.length_ofFn]

theorem write_marked {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) (position : Fin N) :
    bit key (point horizon position
      (choose (blockBits (PolynomialBlocks.blocks N 4 horizon key position)))) =
        marked (PolynomialBlocks.blocks N 4 horizon key position) := by
  rw [← block_bit horizon key position
    (choose (blockBits (PolynomialBlocks.blocks N 4 horizon key position))),
    choose_marked (blockBits (PolynomialBlocks.blocks N 4 horizon key position))]
  rfl

theorem writer_mean {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (enough : 4 ≤ W) (field_budget : W*2 ≤ BinaryGenerator.cardinal) (position : Fin N) :
    (EntropyVector.seedProgram W).expect (fun key => FiniteBernoulli.realValue
      (marked (PolynomialBlocks.blocks N 4 horizon key position))) = 255/256 := by
  have law := PolynomialBlocks.marginal_law horizon position enough field_budget
  calc
    _ = ((EntropyVector.seedProgram W).map
        (fun key => PolynomialBlocks.blocks N 4 horizon key position)).expect
          (fun key => FiniteBernoulli.realValue (marked key)) := (Program.expect_map _ _ _).symm
    _ = (EntropyVector.seedProgram 4).expect
        (fun key => FiniteBernoulli.realValue (marked key)) := by
      rw [Program.expect_eq_integral, Program.law_map, law, ← Program.expect_eq_integral]
    _ = _ := marked_mean

/-- The candidate selection creates pairwise-independent marked outputs
from 16-wise polynomial words. Full-vector IID is neither asserted nor used. -/
theorem writer_second_moment {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (enough : 8 ≤ W) (field_budget : W*2 ≤ BinaryGenerator.cardinal) :
    (EntropyVector.seedProgram W).expect (fun key =>
      FiniteBernoulli.centeredCount
        (fun position key => marked (PolynomialBlocks.blocks N 4 horizon key position))
          (255/256) key^2) = N*(255/256)*(1/256) := by
  have independent := PolynomialBlocks.limited_independent (k := 2) (width := 4)
    horizon enough field_budget
  have result := FiniteBernoulli.second_moment (EntropyVector.seedProgram W)
    (fun position key => marked (PolynomialBlocks.blocks N 4 horizon key position))
    (fun position => measurable_marked.comp (PolynomialBlocks.measurable_block horizon position))
    (255/256) (fun position => writer_mean horizon (by omega) field_budget position)
    (fun _ _ different => (independent.independent (by decide) _ _ different).comp
      measurable_marked measurable_marked)
  calc
    _ = (N : ℝ)*(255/256)*(1-255/256) := result
    _ = _ := by ring

end Stochastic.WatermarkRobust
