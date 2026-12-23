-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Outcome
public import Mathlib.Probability.Independence.InfinitePi
@[expose] public section

namespace Stochastic.CFTP
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ChoiceStream

def tail {L : Nat} (source : Nat → Fin L) : Nat → Fin L := fun n => source (n + 1)

@[fun_prop] theorem measurable_tail {L : Nat} : Measurable (tail (L := L)) :=
  Measurable.of_eval (fun n => measurable_pi_apply (n + 1))

theorem tail_law {L : Nat} (choices : PMF (Fin L)) :
    (measure choices).map tail = measure choices := by
  unfold measure tail
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Nat => choices.toMeasure)
    (f := Nat.succ) Nat.succ_injective

/-- The newest map is independent of the entire older source, rather than
just each older coordinate separately. -/
theorem head_tail_independent {L : Nat} (choices : PMF (Fin L)) :
    IndepFun (fun source : Nat → Fin L => source 0) tail (measure choices) := by
  have family : iIndepFun (fun n (source : Nat → Fin L) => source n) (measure choices) := by
    unfold measure
    exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have disjoint : Disjoint ({0} : Set Nat) {n | n ≠ 0} := by
    simp
  have tuples := family.indepFun_set ({0} : Set Nat) {n | n ≠ 0} disjoint
    (fun n => measurable_pi_apply n)
  have head : Measurable (fun source : ({0} : Set Nat) → Fin L => source ⟨0, by simp⟩) :=
    measurable_pi_apply _
  have older : Measurable (fun source : {n : Nat | n ≠ 0} → Fin L =>
      fun n => source ⟨n + 1, Nat.succ_ne_zero n⟩) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  exact tuples.comp head older

theorem head_law {L : Nat} (choices : PMF (Fin L)) :
    (measure choices).map (fun source => source 0) = choices.toMeasure := by
  unfold measure
  exact Measure.infinitePi_map_eval (fun _ => choices.toMeasure) 0

end ChoiceStream

/-- The hypothesis of classical CFTP: some finite backward composition
coalesces almost surely. Individual transition maps need not be constant. -/
def AlmostSureCoalescence {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L)) : Prop :=
  ∀ᵐ source ∂ChoiceStream.measure choices,
    ∃ n output, prefixOutput positive images n source = some output

theorem almostSureCoalescence_iff {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L)) :
    AlmostSureCoalescence positive images choices ↔
      (ChoiceStream.measure choices) {source | outcome positive images source = none} = 0 := by
  have sets : {source | ¬ ∃ n output, prefixOutput positive images n source = some output} =
      {source | outcome positive images source = none} := by
    ext source
    simp only [Set.mem_ofPred_eq, not_exists, outcome_none_iff]
    constructor
    · intro absent n
      cases h : prefixOutput positive images n source with
      | none => rfl
      | some output => exact False.elim (absent n output h)
    · intro absent n output accepted
      rw [absent n] at accepted
      cases accepted
  rw [AlmostSureCoalescence, ae_iff, sets]

theorem prefix_head_of_tail {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) (n : Nat) (output : Fin N)
    (accepted : prefixOutput positive images n (ChoiceStream.tail source) = some output) :
    prefixOutput positive images (n + 1) source = some ((images (source 0)).apply output) := by
  cases n with
  | zero => cases accepted
  | succ n =>
    change ((images (source 0)).prepend
      (composePrefix images (n + 1) (Fin.tail (ChoiceStream.take (n + 2) source)))).collapse positive = _
    have tail_eq : Fin.tail (ChoiceStream.take (n + 2) source) =
        ChoiceStream.take (n + 1) (ChoiceStream.tail source) := by
      funext i
      rfl
    rw [tail_eq]
    apply (StateMap.collapse_some positive _ _).mpr
    intro state
    rw [StateMap.apply_prepend]
    congr 1
    exact (StateMap.collapse_some positive _ output).mp accepted state

/-- A finite acceptance of the older source determines the full output by
applying the newest transition to the older accepted state. -/
theorem outcome_head_of_tail {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) (output : Fin N)
    (accepted : outcome positive images (ChoiceStream.tail source) = some output) :
    outcome positive images source = some ((images (source 0)).apply output) := by
  obtain ⟨n, hn⟩ := (outcome_some_iff positive images _ output).mp accepted
  exact outcome_of_accepted positive images source (n + 1) _
    (prefix_head_of_tail positive images source n output hn)

/-- The complete optional output law. Divergence remains the explicit none
atom; this definition does not condition on successful execution. -/
noncomputable def generalOutcomeLaw {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L)) : PMF (Option (Fin N)) :=
  haveI : IsProbabilityMeasure ((ChoiceStream.measure choices).map (outcome positive images)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_outcome positive images).aemeasurable).mpr
      inferInstance
  ((ChoiceStream.measure choices).map (outcome positive images)).toPMF

theorem generalOutcomeLaw_measure {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L)) :
    (generalOutcomeLaw positive images choices).toMeasure =
      (ChoiceStream.measure choices).map (outcome positive images) :=
  Measure.toPMF_toMeasure _

theorem generalOutcomeLaw_none {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : AlmostSureCoalescence positive images choices) :
    generalOutcomeLaw positive images choices none = 0 := by
  rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton none),
    generalOutcomeLaw_measure, Measure.map_apply (measurable_outcome positive images)
      (measurableSet_singleton none)]
  exact (almostSureCoalescence_iff positive images choices).mp coalescence

/-- The stationary distribution is constructed from the unconditioned CFTP
output atoms. Its normalization follows from almost-sure coalescence. -/
noncomputable def coalescedLaw {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : AlmostSureCoalescence positive images choices) : PMF (Fin N) :=
  PMF.ofFintype (fun output => generalOutcomeLaw positive images choices (some output)) (by
    have normalized := (generalOutcomeLaw positive images choices).tsum_coe
    rw [tsum_fintype, Fintype.sum_option, generalOutcomeLaw_none positive images choices coalescence,
      zero_add] at normalized
    exact normalized)

theorem coalescedLaw_optional {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : AlmostSureCoalescence positive images choices) :
    (coalescedLaw positive images choices coalescence).map some =
      generalOutcomeLaw positive images choices := by
  apply PMF.ext
  intro output
  cases output with
  | none =>
    rw [generalOutcomeLaw_none positive images choices coalescence]
    simp [PMF.map_apply]
  | some output =>
    rw [PMF.map_apply]
    simp only [coalescedLaw, PMF.ofFintype_apply, Option.some.injEq]
    rw [tsum_eq_single output]
    · simp only [ite_true]
    · intro other different
      exact ite_eq_right (Ne.symm different)

private noncomputable def pairLaw {α β : Type} (left : PMF α) (right : PMF β) : PMF (α × β) :=
  left.bind (fun value => right.map (Prod.mk value))

private theorem pairLaw_apply {α β : Type} (left : PMF α) (right : PMF β) (a : α) (b : β) :
    pairLaw left right (a, b) = left a * right b := by
  classical
  have inner (other : α) : (right.map (Prod.mk other)) (a, b) =
      if a = other then right b else 0 := by
    rw [PMF.map_apply]
    by_cases same : a = other
    · subst other
      rw [ite_eq_left rfl, tsum_eq_single b]
      · simp
      · intro value different
        exact ite_eq_right (by intro equal; exact different (Prod.mk.inj equal).2.symm)
    · rw [ite_eq_right same]
      calc
        _ = ∑' _ : β, (0 : ℝ≥0∞) := tsum_congr (fun value =>
          ite_eq_right (by intro equal; exact same (Prod.mk.inj equal).1))
        _ = 0 := tsum_zero
  rw [pairLaw, PMF.bind_apply]
  simp_rw [inner, mul_ite, mul_zero]
  rw [tsum_eq_single a]
  · simp
  · intro value different
    exact ite_eq_right (Ne.symm different)

private theorem pairLaw_measure {α β : Type} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (left : PMF α) (right : PMF β) :
    (pairLaw left right).toMeasure = left.toMeasure.prod right.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    Set.singleton_prod_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, b)), pairLaw_apply]

/-- Under almost-sure backward coalescence the output law is invariant under
an independent new transition. This is derived from source independence and
the composition order, with no stationary target supplied. -/
theorem generalOutcomeLaw_fixed_point {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : AlmostSureCoalescence positive images choices) :
    generalOutcomeLaw positive images choices = choices.bind
      (fun choice => (generalOutcomeLaw positive images choices).map
        (Option.map (images choice).apply)) := by
  let μ := ChoiceStream.measure choices
  let older := fun source => outcome positive images (ChoiceStream.tail source)
  let update := fun pair : Fin L × Option (Fin N) => pair.2.map (images pair.1).apply
  have headMeasurable : Measurable (fun source : Nat → Fin L => source 0) :=
    measurable_pi_apply 0
  have olderMeasurable : Measurable older :=
    (measurable_outcome positive images).comp ChoiceStream.measurable_tail
  have olderCoalescence : ∀ᵐ source ∂μ, ∃ n output,
      prefixOutput positive images n (ChoiceStream.tail source) = some output := by
    apply ae_of_ae_map (μ := μ)
      (p := fun source => ∃ n output, prefixOutput positive images n source = some output)
      ChoiceStream.measurable_tail.aemeasurable
    change ∀ᵐ source ∂(ChoiceStream.measure choices).map ChoiceStream.tail,
      ∃ n output, prefixOutput positive images n source = some output
    rw [ChoiceStream.tail_law]
    exact coalescence
  have recursion : outcome positive images =ᵐ[μ]
      (fun source => update (source 0, older source)) := by
    filter_upwards [olderCoalescence] with source accepted
    obtain ⟨n, output, hn⟩ := accepted
    have ho := outcome_of_accepted positive images (ChoiceStream.tail source) n output hn
    rw [outcome_head_of_tail positive images source output ho]
    dsimp only [update, older]
    rw [ho]
    rfl
  have independent : IndepFun (fun source : Nat → Fin L => source 0) older μ :=
    (ChoiceStream.head_tail_independent choices).comp measurable_id (measurable_outcome positive images)
  have joint := independent.map_prod_eq_prod_map_map headMeasurable.aemeasurable
    olderMeasurable.aemeasurable
  have olderLaw : μ.map older = (generalOutcomeLaw positive images choices).toMeasure := by
    rw [generalOutcomeLaw_measure]
    change μ.map (outcome positive images ∘ ChoiceStream.tail) = _
    rw [← Measure.map_map (measurable_outcome positive images) ChoiceStream.measurable_tail,
      ChoiceStream.tail_law]
  rw [ChoiceStream.head_law, olderLaw, ← pairLaw_measure] at joint
  have updateMeasurable : Measurable update := measurable_of_countable update
  apply PMF.toMeasure_inj.mp
  rw [generalOutcomeLaw_measure, Measure.map_congr recursion]
  change μ.map (update ∘ (fun source => (source 0, older source))) = _
  rw [← Measure.map_map updateMeasurable (headMeasurable.prodMk olderMeasurable), joint,
    PMF.toMeasure_map update _ updateMeasurable]
  congr 1
  rw [pairLaw, PMF.map_bind]
  apply congrArg choices.bind
  funext choice
  rw [PMF.map_comp]
  rfl

/-- The CFTP output is stationary as a conclusion. Only almost-sure
coalescence of backward compositions is assumed. -/
theorem coalescedLaw_stationary {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : AlmostSureCoalescence positive images choices) :
    Stationary (choices.map images) (coalescedLaw positive images choices coalescence) := by
  have fixed := generalOutcomeLaw_fixed_point positive images choices coalescence
  rw [← coalescedLaw_optional positive images choices coalescence] at fixed
  have transition : choices.bind (fun choice =>
      ((coalescedLaw positive images choices coalescence).map some).map
        (Option.map (images choice).apply)) =
      (randomApply (choices.map images) (coalescedLaw positive images choices coalescence)).map some := by
    unfold randomApply
    rw [PMF.bind_map, PMF.map_bind]
    apply congrArg choices.bind
    funext choice
    change ((coalescedLaw positive images choices coalescence).map some).map
      (Option.map (images choice).apply) =
      ((coalescedLaw positive images choices coalescence).map (images choice).apply).map some
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [transition] at fixed
  apply PMF.ext
  intro output
  have atoms := congrArg (fun law : PMF (Option (Fin N)) => law (some output)) fixed
  simpa [PMF.map_apply, Option.some.injEq, eq_comm] using atoms.symm

/-- The unconditioned optional execution law is the stationary distribution
embedded with some, and the none atom has zero mass. -/
theorem generalOutcome_stationary_law {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : AlmostSureCoalescence positive images choices) :
    (ChoiceStream.measure choices).map (outcome positive images) =
      ((coalescedLaw positive images choices coalescence).map some).toMeasure := by
  rw [coalescedLaw_optional, generalOutcomeLaw_measure]

end Stochastic.CFTP
