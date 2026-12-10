-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryArithmetic
public import Stochastic.Randomness.RademacherFamily

@[expose] public section

/-! The two bit functionals used by the scaled affine SR stream. Their
native formulas follow from the same carryless multiplication loop used by
the executable. -/

namespace Stochastic.BinaryField

def low (word : Word) : Bool := word.getLsbD 0
def high (word : Word) : Bool := word.getLsbD 31

theorem multiply_comm (a b : Word) : multiply a b = multiply b a := by
  apply wordEquiv.injective
  change encode (multiply a b) = encode (multiply b a)
  rw [encode_multiply,encode_multiply,mul_comm]

theorem mulLoop_zero (n : Nat) (a acc : Word) : mulLoop n a (0#32) acc = acc := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [mulLoop]
    change mulLoop n (xtime a) (0#32) acc = acc
    exact ih _

theorem multiply_two (a : Word) : multiply (2#32) a = xtime a := by
  rw [multiply_comm]
  unfold multiply
  rw [mulLoop]
  change mulLoop 31 (xtime a) (1#32) (0#32) = _
  rw [mulLoop]
  change mulLoop 30 (xtime (xtime a)) (0#32) ((0#32) ^^^ xtime a) = _
  rw [mulLoop_zero,BitVec.zero_xor]

theorem multiply_three (a : Word) : multiply (3#32) a = a ^^^ xtime a := by
  rw [multiply_comm]
  unfold multiply
  rw [mulLoop]
  change mulLoop 31 (xtime a) (1#32) ((0#32) ^^^ a) = _
  rw [BitVec.zero_xor]
  rw [mulLoop]
  change mulLoop 30 (xtime (xtime a)) (0#32) (a ^^^ xtime a) = _
  rw [mulLoop_zero]

theorem low_xtime (a : Word) : low (xtime a) = high a := by
  unfold low high xtime
  cases a.getLsbD 31 <;>
    simp [taps]

theorem low_multiply_two (a : Word) : low (multiply (2#32) a) = high a := by
  rw [multiply_two,low_xtime]

theorem low_multiply_three (a : Word) : low (multiply (3#32) a) = (low a ^^ high a) := by
  rw [multiply_three]
  simp only [low,BitVec.getLsbD_xor]
  exact congrArg (fun bit => a.getLsbD 0 ^^ bit) (low_xtime a)

end Stochastic.BinaryField
