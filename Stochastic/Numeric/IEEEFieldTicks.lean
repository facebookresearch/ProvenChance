-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEEUnitOrder

@[expose] public section

namespace Stochastic.Numeric.IEEEUnit

def fieldTicks (exponent fraction : Nat) : Nat :=
  if exponent = 0 then fraction else (significands+fraction)*2^(exponent-1)

theorem fields_code_div (exponent fraction : Nat) (hf : fraction < significands) :
    (exponent*significands+fraction)/significands = exponent := by
  rw [Nat.add_comm, Nat.add_mul_div_right fraction exponent significands_positive,
    Nat.div_eq_of_lt hf, Nat.zero_add]

theorem fields_code_mod (exponent fraction : Nat) (hf : fraction < significands) :
    (exponent*significands+fraction)%significands = fraction := by
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt hf]
  exact Nat.mod_eq_of_lt hf

theorem ticks_fields (exponent fraction : Nat) (hf : fraction < significands) :
    ticks (exponent*significands+fraction) = fieldTicks exponent fraction := by
  simp only [ticks, fields_code_div _ _ hf, fields_code_mod _ _ hf, fieldTicks]

end Stochastic.Numeric.IEEEUnit
