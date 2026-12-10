-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.SRCell
public import Stochastic.Randomness.NativeEven

@[expose] public section

/-! Native binary64 vector quantization with cached FloatLib endpoints and
GF(2^32) coefficients. Every accepted plan produces finite stored outputs
for every complete key, with no fallback or random rejection. -/

namespace Stochastic.SRVector

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

structure Plan (N : Nat) where
  cells : Vector (SRCell.Cell FloatFormat.binary64) N
  horizon : N ≤ BinaryGenerator.cardinal

def Plan.cell {N : Nat} (plan : Plan N) (i : Fin N) : SRCell.Cell FloatFormat.binary64 :=
  plan.cells[i.val]

def Plan.point {N : Nat} (plan : Plan N) : Fin N → Fin BinaryGenerator.cardinal :=
  Fin.castLE plan.horizon

/-- A prepared plan retains every supplied exact input. The postcondition is
checked before any entropy is requested. -/
structure Prepared {N : Nat} (values : Vector ℚ N) where
  plan : Plan N
  inputs : ∀ i : Fin N, (plan.cell i).input = values[i.val]

def prepare {N : Nat} (values : Vector ℚ N) (horizon : N ≤ BinaryGenerator.cardinal) :
    Except String (Prepared values) := do
  let cells ← values.mapM fun value =>
    match SRCell.checked FloatFormat.binary64 value with
    | some cell => pure cell
    | none => .error "input has no finite FloatLib cell with exact interpolation"
  let plan : Plan N := ⟨cells,horizon⟩
  if h : ∀ i : Fin N, (plan.cell i).input = values[i.val] then
    return ⟨plan,h⟩
  else
    .error "the prepared rounding plan failed its exact input check"

structure Run (N : Nat) where
  words : Vector (Fin BinaryGenerator.cardinal) N
  values : Vector Float N

/-- Endpoint construction is done once per coordinate, polynomial
coefficients once per key, and every counter word is evaluated once. -/
def Plan.execute {W N : Nat} (plan : Plan N) (source : EntropyVector.Words W) : Run N :=
  let rounders := Vector.ofFn (fun i : Fin N => (plan.cell i).runtime)
  let counter := NativeEven.counter source
  let words := Vector.ofFn (fun i : Fin N => counter (plan.point i))
  let values := Vector.ofFn (fun i : Fin N => rounders[i.val] words[i.val])
  ⟨words,values⟩

def Plan.round {W N : Nat} (plan : Plan N) (source : EntropyVector.Words W) : Vector Float N :=
  (plan.execute source).values

theorem Plan.execute_words {W N : Nat} (plan : Plan N) (source : EntropyVector.Words W) (i : Fin N) :
    (plan.execute source).words[i.val] = BinaryGenerator.seededIndex source (plan.point i) := by
  simp only [Plan.execute,Vector.getElem_ofFn,NativeEven.counter_eq]

theorem Plan.round_get {W N : Nat} (plan : Plan N) (source : EntropyVector.Words W) (i : Fin N) :
    (plan.round source)[i.val] = (plan.cell i).runtime (BinaryGenerator.seededIndex source (plan.point i)) := by
  simp only [Plan.round,Plan.execute,Vector.getElem_ofFn,NativeEven.counter_eq]

theorem Plan.round_finite {W N : Nat} (plan : Plan N) (source : EntropyVector.Words W) (i : Fin N) :
    ((plan.round source)[i.val]).isFinite = true := by
  rw [plan.round_get]
  exact (plan.cell i).runtime_finite _

theorem Plan.round_observed {W N : Nat} (plan : Plan N) (source : EntropyVector.Words W) (i : Fin N) :
    Numeric.IEEE.observed ((plan.round source)[i.val]) =
      (plan.cell i).value (BinaryGenerator.seededIndex source (plan.point i)) := by
  rw [plan.round_get]
  exact (plan.cell i).runtime_observed _

/-- This observes the stored native vector. Its weighted error is a real
linear form in the quantization errors; no native accumulator is hidden. -/
def Plan.weightedError {W N : Nat} (plan : Plan N) (weights : Fin N → ℚ)
    (source : EntropyVector.Words W) : ℚ :=
  let values := plan.round source
  ∑ i : Fin N, weights i*(Numeric.IEEE.observed values[i.val]-(plan.cell i).input)

def Plan.drift {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) : ℚ :=
  ∑ i : Fin N, weights i*(plan.cell i).drift

def Plan.driftBound {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) : ℚ :=
  ∑ i : Fin N, |weights i| * (plan.cell i).gap/(BinaryGenerator.cardinal : ℚ)

def Plan.energy {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) : ℚ :=
  ∑ i : Fin N, weights i^2*(plan.cell i).gap^2

def Plan.momentBound {N : Nat} (plan : Plan N) (weights : Fin N → ℚ) (m : Nat) : ℚ :=
  2*(6*(m : ℚ))^m*(plan.energy weights)^m

end Stochastic.SRVector
