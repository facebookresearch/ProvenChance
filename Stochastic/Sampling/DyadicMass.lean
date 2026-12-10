-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.DyadicCells
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Exact point masses of an ordered integer-cell sampler. The size of a
decoder fiber is certified by an explicit equivalence, so no concrete cell
table is enumerated or accepted on a runtime test's authority. -/

namespace Stochastic.DyadicCells

open scoped BigOperators ENNReal

def Partition.fiberEquiv (partition : Partition) (cell : Fin partition.cells) :
    {ticket : Fin partition.total // partition.native ticket = cell} ≃
      Fin (partition.cut (cell.val+1)-partition.cut cell.val) where
  toFun ticket := ⟨ticket.val.val-partition.cut cell.val,by
    have h := (partition.native_eq_iff ticket.val cell).mp ticket.property
    omega⟩
  invFun index :=
    let hcut := partition.cut_bounds (cell.val+1) (Nat.succ_le_of_lt cell.isLt)
    let ticket : Fin partition.total := ⟨partition.cut cell.val+index.val,by
      have hi := index.isLt
      omega⟩
    ⟨ticket,by
      apply (partition.native_eq_iff ticket cell).mpr
      have hi := index.isLt
      dsimp only [ticket]
      constructor <;> omega⟩
  left_inv ticket := by
    apply Subtype.ext
    apply Fin.ext
    have h := (partition.native_eq_iff ticket.val cell).mp ticket.property
    dsimp only
    omega
  right_inv index := by
    apply Fin.ext
    dsimp only
    omega

theorem Partition.native_mass (partition : Partition) (cell : Fin partition.cells) :
    ((uniformLaw partition.total partition.total_positive).map partition.native) cell =
      ((partition.cut (cell.val+1)-partition.cut cell.val : Nat) : ENNReal)/partition.total := by
  classical
  have hcard := Fintype.card_congr (partition.fiberEquiv cell)
  rw [Fintype.card_fin] at hcard
  calc
    _ = (Fintype.card {ticket : Fin partition.total // partition.native ticket = cell} : ENNReal)*
        (partition.total : ENNReal)⁻¹ := by
      simp only [PMF.map_apply,tsum_fintype,uniformLaw_apply]
      calc
        _ = ∑ ticket : Fin partition.total,
            if partition.native ticket = cell then (partition.total : ENNReal)⁻¹ else 0 :=
          Finset.sum_congr rfl (fun ticket _ => by
            by_cases h : cell = partition.native ticket <;> simp only [eq_comm,h,↓reduceIte])
        _ = _ := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const,Fintype.card_subtype,nsmul_eq_mul]
    _ = _ := by rw [hcard,div_eq_mul_inv]

end Stochastic.DyadicCells
