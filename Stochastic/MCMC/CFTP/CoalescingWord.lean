-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Blocks
@[expose] public section

namespace Stochastic.CFTP
open scoped ENNReal BigOperators

/-- A finite word with positive probability has positive probability under
the actual backward composition law, including when different words collide. -/
theorem composePrefix_mem_support {N L : Nat} (images : Fin L → StateMap N)
    (choices : PMF (Fin L)) (block : Nat) (word : Fin block → Fin L)
    (possible : ∀ i, choices (word i) ≠ 0) :
    composePrefix images block word ∈ (mapLaw (choices.map images) block).support := by
  rw [← composePrefix_law images choices block]
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨word, ?_, rfl⟩
  rw [PMF.mem_support_iff, FiniteIID.law_pmf_apply]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => possible i)

/-- A concrete coalescing word is enough to discharge the block hypothesis.
No stationary distribution or constant individual transition is supplied. -/
theorem noncoalescence_lt_one_of_word {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (block : Nat) (word : Fin block → Fin L) (output : Fin N)
    (possible : ∀ i, choices (word i) ≠ 0)
    (coalesces : (composePrefix images block word).collapse positive = some output) :
    noncoalescence positive (mapLaw (choices.map images) block) < 1 := by
  apply lt_of_le_of_ne (noncoalescence_le_one positive _)
  intro equal
  have included := (PMF.toOuterMeasure_apply_eq_one_iff
    (mapLaw (choices.map images) block)
    {map | map.collapse positive = none}).mp equal
  have impossible := included (composePrefix_mem_support images choices block word possible)
  change (composePrefix images block word).collapse positive = none at impossible
  rw [coalesces] at impossible
  cases impossible

/-- Almost-sure termination follows from one positive-probability finite
coalescing word. This gives a checkable route to the classical CFTP premise. -/
theorem almostSureCoalescence_of_word {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (block : Nat) (blockPositive : 0 < block) (word : Fin block → Fin L)
    (output : Fin N) (possible : ∀ i, choices (word i) ≠ 0)
    (coalesces : (composePrefix images block word).collapse positive = some output) :
    AlmostSureCoalescence positive images choices :=
  almostSureCoalescence_of_blocks positive images choices block blockPositive
    (noncoalescence_lt_one_of_word positive images choices block word output possible coalesces)

end Stochastic.CFTP
