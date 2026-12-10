-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.Loop
public import Stochastic.Coupling
public import Stochastic.Analysis.MeanConcentration

@[expose] public section

namespace Stochastic.Numeric.Analysis

open MeasureTheory
open scoped ENNReal

noncomputable def bad (center ε R : ℝ) : Option Budget.Value → Prop
  | none => False
  | some value => ε+R ≤ |(value.represented : ℝ)-center|

def rangeGuard (cap : ℚ) (value : Option Budget.Value) : Option Budget.Value :=
  value.bind (Budget.checkRange cap)

noncomputable def represented (value : Option Budget.Value) : ℝ :=
  match value with
  | none => 0
  | some result => result.represented

/-- The optional error relation is measurable even when the native result
type has no countability instance. A successful value is uniquely specified. -/
theorem measurable_error_relation (R : ℝ) :
    MeasurableSet {xy : ℝ × Option Budget.Value | ∀ result : Budget.Value,
      xy.2 = some result → |(result.represented : ℝ)-xy.1| ≤ R} := by
  have he : {xy : ℝ × Option Budget.Value | ∀ result : Budget.Value,
      xy.2 = some result → |(result.represented : ℝ)-xy.1| ≤ R} =
      {xy | xy.2 = none} ∪ {xy | |represented xy.2-xy.1| ≤ R} := by
    ext xy
    cases hv : xy.2 <;> simp [hv, represented]
  rw [he]
  have hn : MeasurableSet {xy : ℝ × Option Budget.Value | xy.2 = none} :=
    (MeasurableSet.singleton none).preimage measurable_snd
  have hr : Measurable (represented : Option Budget.Value → ℝ) := Measurable.of_discrete
  have hb : MeasurableSet {xy : ℝ × Option Budget.Value | |represented xy.2-xy.1| ≤ R} := by
    exact measurableSet_le (by fun_prop) measurable_const
  exact hn.union hb

/-- A pre-execution budget enlarges the statistical interval. This theorem
uses the actual finite IEEE decoding, including input conversion error. -/
theorem deviation_transfer {p : Probability ℝ} {q : Probability (Option Budget.Value)}
    (c : Coupling p q) (center ε R : ℝ)
    (herror : ∀ᵐ xy ∂c.joint.measure, ∀ value : Budget.Value, xy.2 = some value →
      |(value.represented : ℝ)-xy.1| ≤ R) :
    q.measure {value | bad center ε R value} ≤ p.measure {x | ε ≤ |x-center|} := by
  rw [← c.snd, ← c.fst,
    Measure.map_apply measurable_snd MeasurableSet.of_discrete,
    Measure.map_apply measurable_fst (by stoch_measurability)]
  apply measure_mono_ae
  filter_upwards [herror] with xy hxy
  intro hbad
  cases hv : xy.2 with
  | none => simp only [Set.mem_preimage, Set.mem_ofPred_eq, hv, bad] at hbad
  | some value =>
    have he := hxy value hv
    change bad center ε R xy.2 at hbad
    rw [hv] at hbad
    change ε+R ≤ |(value.represented : ℝ)-center| at hbad
    change ε ≤ |xy.1-center|
    linarith [abs_sub_le (value.represented : ℝ) xy.1 center]

/-- This bound includes pre-existing arithmetic failures and the probability
of crossing a declared finite range. It can use a Gaussian, Hoeffding, or
martingale tail bound for the ideal observable. -/
theorem range_guard_bound {p : Probability ℝ} {q : Probability (Option Budget.Value)}
    (c : Coupling p q) (cap : ℚ) (center R : ℝ) (δ : ENNReal)
    (hfailure : q.measure {none} ≤ δ)
    (herror : ∀ᵐ xy ∂c.joint.measure, ∀ value : Budget.Value, xy.2 = some value →
      |(value.represented : ℝ)-xy.1| ≤ R) :
    (q.measure.map (rangeGuard cap)) {none} ≤
      δ+p.measure {x | (cap : ℝ)-R-|center| ≤ |x-center|} := by
  have hsubset : ∀ᵐ xy ∂c.joint.measure,
      xy ∈ {xy | rangeGuard cap xy.2 = none} →
        xy ∈ {xy | xy.2 = none} ∪ {xy | (cap : ℝ)-R-|center| ≤ |xy.1-center|} := by
    filter_upwards [herror] with xy hxy
    intro hguard
    cases hv : xy.2 with
    | none => exact Or.inl hv
    | some value =>
      apply Or.inr
      have hg : Budget.checkRange cap value = none := by
        change rangeGuard cap xy.2 = none at hguard
        simpa only [hv, rangeGuard, Option.bind_some] using hguard
      have hcap : cap ≤ |value.represented| := by
        unfold Budget.checkRange at hg
        split at hg
        · contradiction
        · exact le_of_not_gt ‹_›
      have hcapR : (cap : ℝ) ≤ |(value.represented : ℝ)| := by exact_mod_cast hcap
      have he := hxy value hv
      have h1 := abs_sub_le (value.represented : ℝ) xy.1 0
      have h2 := abs_sub_le xy.1 center 0
      simp only [sub_zero] at h1 h2
      change (cap : ℝ)-R-|center| ≤ |xy.1-center|
      linarith
  have hn : c.joint.measure {xy | xy.2 = none} = q.measure {none} := by
    rw [← c.snd, Measure.map_apply measurable_snd (MeasurableSet.singleton none)]
    rfl
  have hi : c.joint.measure {xy | (cap : ℝ)-R-|center| ≤ |xy.1-center|} =
      p.measure {x | (cap : ℝ)-R-|center| ≤ |x-center|} := by
    rw [← c.fst, Measure.map_apply measurable_fst (by stoch_measurability)]
    rfl
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton none)]
  calc
    _ = c.joint.measure {xy | rangeGuard cap xy.2 = none} := by
      rw [← c.snd, Measure.map_apply measurable_snd MeasurableSet.of_discrete]
      rfl
    _ ≤ c.joint.measure ({xy | xy.2 = none} ∪
        {xy | (cap : ℝ)-R-|center| ≤ |xy.1-center|}) := measure_mono_ae hsubset
    _ ≤ c.joint.measure {xy | xy.2 = none}+
        c.joint.measure {xy | (cap : ℝ)-R-|center| ≤ |xy.1-center|} := measure_union_le _ _
    _ = q.measure {none}+p.measure {x | (cap : ℝ)-R-|center| ≤ |x-center|} := by rw [hn, hi]
    _ ≤ _ := add_le_add hfailure le_rfl

end Stochastic.Numeric.Analysis
