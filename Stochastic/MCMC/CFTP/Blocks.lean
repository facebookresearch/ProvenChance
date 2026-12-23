-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.GeneralBitLaw
public import Stochastic.MCMC.CFTP.ProbabilityLimit
@[expose] public section

namespace Stochastic.CFTP
open Filter MeasureTheory
open scoped ENNReal Topology

theorem mapLaw_append {N : Nat} (maps : PMF (StateMap N)) (recent older : Nat) :
    mapLaw maps (recent + older) = (mapLaw maps recent).bind
      (fun head => (mapLaw maps older).map head.prepend) := by
  induction recent with
  | zero =>
      simp only [Nat.zero_add, mapLaw, PMF.pure_bind]
      have identity : (StateMap.identity N).prepend = id := funext StateMap.identity_prepend
      rw [identity, PMF.map_id]
  | succ recent ih =>
      rw [Nat.succ_add, mapLaw, ih, mapLaw, PMF.bind_bind]
      simp_rw [PMF.map_bind]
      apply congrArg maps.bind
      funext first
      rw [PMF.bind_map]
      apply congrArg (mapLaw maps recent).bind
      funext second
      rw [PMF.map_comp]
      apply congrArg (mapLaw maps older).map
      funext third
      exact (StateMap.prepend_associative first second third).symm

/-- Grouping IID transitions into blocks preserves their actual composition
law and order. A coalescing block can consist entirely of nonconstant maps. -/
theorem mapLaw_blocks {N : Nat} (maps : PMF (StateMap N)) (block count : Nat) :
    mapLaw maps (block * count) = mapLaw (mapLaw maps block) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Nat.mul_succ, Nat.add_comm, mapLaw_append, ih]
      rfl

theorem output_failure_noncoalescence {N : Nat} (positive : 0 < N)
    (maps : PMF (StateMap N)) (steps : Nat) (nonempty : 0 < steps) :
    outputLaw positive maps steps none = noncoalescence positive (mapLaw maps steps) := by
  rw [outputLaw, ite_eq_right (Nat.ne_of_gt nonempty), PMF.map_apply]
  unfold noncoalescence
  rw [PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro map
  cases failed : map.collapse positive <;> simp [Set.indicator, failed]

/-- A finite block with positive coalescence probability gives a geometric
tail at every block horizon, without any one-step coalescence condition. -/
theorem output_failure_blocks {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (block : Nat) (blockPositive : 0 < block) (count : Nat) :
    outputLaw positive maps (block * count) none ≤
      (noncoalescence positive (mapLaw maps block))^count := by
  cases count with
  | zero => simp [outputLaw]
  | succ count =>
      rw [output_failure_noncoalescence positive maps _ (Nat.mul_pos blockPositive (by omega)),
        mapLaw_blocks]
      exact geometric_noncoalescence positive (mapLaw maps block) (count + 1)

/-- The classical CFTP hypothesis is proved from a positive-probability
coalescing block. Individual updates may all be nonconstant. -/
theorem almostSureCoalescence_of_blocks {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (block : Nat) (blockPositive : 0 < block)
    (coalescence : noncoalescence positive (mapLaw (choices.map images) block) < 1) :
    AlmostSureCoalescence positive images choices := by
  apply (almostSureCoalescence_iff positive images choices).mpr
  have bound (count : Nat) :
      (ChoiceStream.measure choices) {source | outcome positive images source = none} ≤
        (noncoalescence positive (mapLaw (choices.map images) block))^count := by
    calc
      _ ≤ (ChoiceStream.measure choices)
          {source | prefixOutput positive images (block * count) source = none} := by
        apply measure_mono
        intro source absent
        exact (outcome_none_iff positive images source).mp absent (block * count)
      _ = outputLaw positive (choices.map images) (block * count) none :=
        prefix_atom positive images choices (block * count) none
      _ ≤ _ := output_failure_blocks positive (choices.map images) block blockPositive count
  have limit := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one coalescence
  have zero : (ChoiceStream.measure choices) {source | outcome positive images source = none} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds limit (Eventually.of_forall bound)
  exact le_antisymm zero zero_le

end Stochastic.CFTP
