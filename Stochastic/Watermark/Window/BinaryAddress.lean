-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.ModelLaw
@[expose] public section
namespace Stochastic.WatermarkWindow

/-- Contexts occupy the first checked address block; times occupy the next.
No hash collision approximation is used in this finite context interface. -/
def address {C : Nat} : Fin C ⊕ Nat → Nat
  | .inl point => point.val
  | .inr time => C+time

/-- The native field index uses the same explicit modulo operation as all
binary-field queries. Checked horizons below prove that it never aliases. -/
def binaryAddress {C : Nat} (point : Fin C ⊕ Nat) : Fin BinaryGenerator.cardinal :=
  ⟨address point % BinaryGenerator.cardinal,Nat.mod_lt _ BinaryGenerator.cardinal_positive⟩

def addressEmbedding {C H : Nat} (limit : C+H≤BinaryGenerator.cardinal) :
    (Fin C ⊕ Fin H) ↪ Fin BinaryGenerator.cardinal where
  toFun point := match point with
    | .inl p => ⟨p.val,by omega⟩
    | .inr t => ⟨C+t.val,by omega⟩
  inj' left right equal := by
    have values := congrArg Fin.val equal
    cases left with
    | inl a =>
      cases right with
      | inl b =>
        change a.val=b.val at values
        exact congrArg Sum.inl (Fin.ext values)
      | inr b =>
        change a.val=C+b.val at values
        omega
    | inr a =>
      cases right with
      | inl b =>
        change C+a.val=b.val at values
        omega
      | inr b =>
        change C+a.val=C+b.val at values
        exact congrArg Sum.inr (Fin.ext (by omega))

/-- The admitted finite address and the actual native modulo address agree
on every context and every time queried within the horizon. -/
theorem restricted_binaryAddress {C H : Nat} (limit : C+H≤BinaryGenerator.cardinal)
    (point : Fin C ⊕ Fin H) : restricted (@binaryAddress C) point=addressEmbedding limit point := by
  apply Fin.ext
  cases point with
  | inl p =>
    change p.val % BinaryGenerator.cardinal=p.val
    exact Nat.mod_eq_of_lt (by omega)
  | inr t =>
    change (C+t.val) % BinaryGenerator.cardinal=C+t.val
    exact Nat.mod_eq_of_lt (by omega)

/-- Actual executable polynomial-key oracle on complete context/time addresses. -/
def binaryKey {n C : Nat} (source : EntropyVector.Words n) (point : Fin C ⊕ Nat) :
    Fin BinaryGenerator.cardinal := BinaryGenerator.seededIndex source (binaryAddress point)

theorem restricted_binaryKey {n C H : Nat} (limit : C+H≤BinaryGenerator.cardinal)
    (source : EntropyVector.Words n) (point : Fin C ⊕ Fin H) :
    restricted (binaryKey source) point=BinaryGenerator.seededIndex source (addressEmbedding limit point) := by
  have same := congrArg (BinaryGenerator.seededIndex source) (restricted_binaryAddress limit point)
  cases point with
  | inl p => exact same
  | inr t => exact same

end Stochastic.WatermarkWindow
