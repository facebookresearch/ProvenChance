-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.SRLinearError

@[expose] public section

/-! A source-independent sign-sum identity for recursive SR blocks.
The entropy function is abstract here, so the algebra does not depend on
evaluation of a native generator or on any probabilistic assumption. -/

namespace Stochastic.Numeric.SRBlock

open scoped BigOperators

theorem activeBitCount_cast_sum {k : Nat} (entropy : Fin (k+2) → Nat) :
    (∑ i : Fin (k+1), ((entropy (Fin.castLE (by omega : k+1 ≤ k+2) i)%2 : Nat) : ℝ)) =
      (activeBitCount entropy : ℝ) := by
  rw [← Nat.cast_sum,Fin.sum_univ_castSucc]
  rfl

theorem centered_units_residues {k : Nat} (entropy : Fin (k+2) → Nat)
    (hparity : entropy ⟨k,by omega⟩%2 = (k+countUp entropy)%2) :
    2*(units k (countUp entropy) : ℝ)-((k : ℝ)+(biasSign k : ℝ))/2 =
      -(1/2 : ℝ)*(∑ i : Fin (k+1),
        (2*((entropy (Fin.castLE (by omega : k+1 ≤ k+2) i)%2 : Nat) : ℝ)-1)) := by
  rw [centered_units_linear entropy hparity,Finset.sum_sub_distrib,← Finset.mul_sum,
    activeBitCount_cast_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  ring

end Stochastic.Numeric.SRBlock
