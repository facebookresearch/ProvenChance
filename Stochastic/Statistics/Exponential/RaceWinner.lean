-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Exponential.RaceMass
public import Stochastic.Sampling.Argmax.Events
@[expose] public section
namespace Stochastic.ExponentialRace
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def winner {n : Nat} (times : Fin (n+1) → ℝ) : Fin (n+1) :=
  OrderedArgmax.choose (fun i => -times i)

theorem measurable_winner (n : Nat) : Measurable (winner (n := n)) :=
  (OrderedArgmax.measurable_choose n).comp (by fun_prop)

theorem strict_winner {n : Nat} (times : Fin (n+1) → ℝ) (index : Fin (n+1))
    (strict : times∈strictWin index) : winner times=index := by
  change OrderedArgmax.choose (fun i => -times i)=index
  apply (OrderedArgmax.choose_eq_iff (fun i => -times i) index).mpr
  intro j
  by_cases same : j=index
  · subst j
    exact ⟨le_rfl,fun _ => le_rfl⟩
  · have less := strict j same
    exact ⟨neg_le_neg less.le,fun equality => False.elim (less.ne (neg_injective equality).symm)⟩

theorem strict_disjoint (n : Nat) : Pairwise (fun i j : Fin (n+1) => Disjoint (strictWin i) (strictWin j)) := by
  intro i j distinct
  apply Set.disjoint_left.mpr
  intro times left right
  exact (left j distinct.symm).asymm (right i distinct)

/-- The analytically computed strict-winning masses sum to one. Thus every
tie that could affect the deterministic winner has probability zero, with
no atomlessness or tie-probability premise supplied by a caller. -/
theorem strict_covers {n : Nat} (rates : Fin (n+1) → ℝ) (positive : ∀ i,0<rates i) :
    ∀ᵐ times ∂(Measure.pi (fun i => expMeasure (rates i))), ∃ i,times∈strictWin i := by
  let probability : ∀ i,IsProbabilityMeasure (expMeasure (rates i)) := fun i =>
    isProbabilityMeasure_expMeasure (positive i)
  have mass : (Measure.pi (fun i => expMeasure (rates i))).real (⋃ i,strictWin i)=1 := by
    rw [measureReal_iUnion_fintype (strict_disjoint n) (fun i => measurable_strictWin i)]
    simp only [win_mass rates positive]
    rw [← Finset.sum_div,div_self (ne_of_gt (sum_positive rates positive))]
  have empty : (Measure.pi (fun i => expMeasure (rates i))) (⋃ i,strictWin i)ᶜ=0 := by
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    rw [measureReal_compl (MeasurableSet.iUnion (fun i => measurable_strictWin i)),mass,probReal_univ]
    exact sub_self _
  have member : ∀ᵐ times ∂(Measure.pi (fun i => expMeasure (rates i))),times∈⋃ i,strictWin i :=
    ae_iff.mpr empty
  simpa only [Set.mem_iUnion] using member

theorem winner_mass {n : Nat} (rates : Fin (n+1) → ℝ) (positive : ∀ i,0<rates i)
    (index : Fin (n+1)) :
    ((Measure.pi (fun i => expMeasure (rates i))).map winner).real {index}=
      rates index/(∑ i,rates i) := by
  let probability : ∀ i,IsProbabilityMeasure (expMeasure (rates i)) := fun i =>
    isProbabilityMeasure_expMeasure (positive i)
  rw [map_measureReal_apply (measurable_winner n) (measurableSet_singleton index)]
  calc
    _=(Measure.pi (fun i => expMeasure (rates i))).real (strictWin index) := by
      apply measureReal_congr
      filter_upwards [strict_covers rates positive] with times cover
      obtain ⟨i,strict⟩ := cover
      change winner times=index ↔ times∈strictWin index
      constructor
      · intro same
        have index_same : i=index := (strict_winner times i strict).symm.trans same
        exact Eq.mp (congrArg (fun k => times∈strictWin k) index_same) strict
      · intro target
        exact strict_winner times index target
    _=rates index/(∑ i,rates i) := win_mass rates positive index

end Stochastic.ExponentialRace
