-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.IID
public import Stochastic.Tape

@[expose] public section

namespace Stochastic

universe u v

structure Stopped (α : Type u) where
  value : α
  steps : Nat
  halted : Bool
  deriving Repr

def Stopped.advance {α : Type u} (r : Stopped α) : Stopped α := {r with steps := r.steps+1}

def Stopped.map {α : Type u} {β : Type v} (f : α → β) (r : Stopped α) : Stopped β :=
  ⟨f r.value, r.steps, r.halted⟩

instance {α : Type u} [MeasurableSpace α] : MeasurableSpace (Stopped α) :=
  MeasurableSpace.comap (fun r => (r.value, r.steps, r.halted)) inferInstance

namespace Program

variable {α : Type u} {β : Type v}

/-- Stop before drawing once the predicate holds. Exhausting the finite horizon
returns `halted = false`, preserving the distinction between success and timeout. -/
def loopUntil (fuel : Nat) (sample : Program β) (step : α → β → α)
    (done : α → Bool) (initial : α) : Program (Stopped α) :=
  if done initial then .pure ⟨initial, 0, true⟩
  else match fuel with
  | 0 => .pure ⟨initial, 0, false⟩
  | fuel+1 => sample.bind (fun b =>
      (loopUntil fuel sample step done (step initial b)).map Stopped.advance)

theorem loopUntil_map {γ : Type*} (fuel : Nat) (sample : Program β)
    (source : α → β → α) (target : γ → β → γ) (doneSource : α → Bool)
    (doneTarget : γ → Bool) (f : α → γ)
    (hstep : ∀ a b, f (source a b) = target (f a) b)
    (hdone : ∀ a, doneSource a = doneTarget (f a)) (initial : α) :
    (loopUntil fuel sample source doneSource initial).map (Stopped.map f) =
      loopUntil fuel sample target doneTarget (f initial) := by
  induction fuel generalizing initial with
  | zero =>
    simp only [loopUntil, hdone]
    split <;> rfl
  | succ fuel ih =>
    simp only [loopUntil, hdone]
    split
    · rfl
    · rw [map_bind]
      congr 1
      funext b
      rw [map_comp]
      have hmap : Stopped.map f ∘ Stopped.advance = Stopped.advance ∘ Stopped.map f := rfl
      rw [hmap, ← map_comp, ih, hstep]

/-- A deterministic stopping interpretation of a supplied finite sample tape. -/
def scanUntil (fuel : Nat) (step : α → β → α) (done : α → Bool)
    (initial : α) (values : Fin fuel → β) : Stopped α :=
  if done initial then ⟨initial, 0, true⟩
  else match fuel with
  | 0 => ⟨initial, 0, false⟩
  | fuel+1 => (scanUntil fuel step done (step initial (values 0)) (Fin.tail values)).advance

theorem scanUntil_steps (fuel : Nat) (step : α → β → α) (done : α → Bool)
    (initial : α) (values : Fin fuel → β) : (scanUntil fuel step done initial values).steps ≤ fuel := by
  induction fuel generalizing initial with
  | zero => cases h : done initial <;> simp [scanUntil, h]
  | succ fuel ih =>
    by_cases h : done initial = true
    · simp [scanUntil, h]
    · simp only [scanUntil, h, Bool.false_eq_true, Stopped.advance]
      exact Nat.succ_le_succ (ih _ _)

theorem scanUntil_halted (fuel : Nat) (step : α → β → α) (done : α → Bool)
    (initial : α) (values : Fin fuel → β) (h : (scanUntil fuel step done initial values).halted = true) :
    done (scanUntil fuel step done initial values).value = true := by
  induction fuel generalizing initial with
  | zero => cases hd : done initial <;> simp [scanUntil, hd] at h ⊢
  | succ fuel ih =>
    by_cases hd : done initial = true
    · simp [scanUntil, hd]
    · simp only [scanUntil, hd, Bool.false_eq_true, Stopped.advance] at h ⊢
      exact ih _ _ h

/-- If the bounded loop has not stopped, the fixed-horizon state still fails the
predicate. This is the event inclusion used for termination bounds. -/
theorem scanUntil_timeout (fuel : Nat) (step : α → β → α) (done : α → Bool)
    (initial : α) (values : Fin fuel → β) (h : (scanUntil fuel step done initial values).halted = false) :
    done (foldValues step fuel initial values) = false := by
  induction fuel generalizing initial with
  | zero => cases hd : done initial <;> simp [scanUntil, foldValues, hd] at h ⊢
  | succ fuel ih =>
    by_cases hd : done initial = true
    · simp [scanUntil, hd] at h
    · simp only [scanUntil, hd, Bool.false_eq_true, Stopped.advance] at h
      exact ih _ _ h

/-- Early stopping does not draw the unused suffix. Its law nonetheless agrees
with scanning an IID prefix, because unused future samples integrate out. -/
theorem until_law (fuel : Nat) (sample : Program β) (step : α → β → α)
    (done : α → Bool) (initial : α) :
    (loopUntil fuel sample step done initial).law =
      (iid fuel sample).law.map (scanUntil fuel step done initial) := by
  induction fuel generalizing initial with
  | zero =>
    rw [iid, law_pure, PMF.pure_map (scanUntil 0 step done initial) (Fin.elim0 : Fin 0 → β)]
    unfold loopUntil scanUntil
    split <;> rfl
  | succ fuel ih =>
    by_cases hd : done initial = true
    · rw [loopUntil, ite_eq_left hd, law_pure]
      have hs : scanUntil (fuel+1) step done initial =
          Function.const _ (⟨initial, 0, true⟩ : Stopped α) := by
        funext values
        simp [scanUntil, hd]
      rw [hs]
      exact (PMF.map_const _ _).symm
    · rw [loopUntil, ite_eq_right hd]
      simp only [law_bind, law_map, ih, iid, PMF.map_bind, PMF.map_comp]
      congr 1
      funext b
      congr 1
      funext values
      simp [scanUntil, hd]

theorem loopUntil_support_steps (fuel : Nat) (sample : Program β) (step : α → β → α)
    (done : α → Bool) (initial : α) (result : Stopped α)
    (h : result ∈ (loopUntil fuel sample step done initial).law.support) : result.steps ≤ fuel := by
  rw [until_law, PMF.mem_support_map_iff] at h
  obtain ⟨values, _, rfl⟩ := h
  exact scanUntil_steps fuel step done initial values

theorem loopUntil_support_halted (fuel : Nat) (sample : Program β) (step : α → β → α)
    (done : α → Bool) (initial : α) (result : Stopped α)
    (h : result ∈ (loopUntil fuel sample step done initial).law.support)
    (hhalted : result.halted = true) : done result.value = true := by
  rw [until_law, PMF.mem_support_map_iff] at h
  obtain ⟨values, _, rfl⟩ := h
  exact scanUntil_halted fuel step done initial values hhalted

theorem until_prefix_law [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] [MeasurableSingletonClass β] (fuel : Nat) (sample : Program β)
    (step : α → β → α) (done : α → Bool) (initial : α) :
    (loopUntil fuel sample step done initial).law.toMeasure =
      (Tape.law (Probability.ofProgram sample)).map
        (fun tape => scanUntil fuel step done initial (Tape.take fuel tape)) := by
  have hf : Measurable (scanUntil fuel step done initial) := Measurable.of_discrete
  rw [until_law, ← PMF.toMeasure_map _ _ hf, ← Tape.program_prefix_law sample fuel,
    MeasureTheory.Measure.map_map hf (Tape.measurable_prefix fuel)]
  rfl

/-- A stopping guarantee reduces to an ordinary fixed-horizon guarantee. -/
theorem until_timeout_bound (fuel : Nat) (sample : Program β) (step : α → β → α)
    (done : α → Bool) (initial : α) :
    (loopUntil fuel sample step done initial).law.toOuterMeasure {r | r.halted = false} ≤
      (foldSamples fuel sample step initial).law.toOuterMeasure {a | done a = false} := by
  rw [until_law, PMF.toOuterMeasure_map_apply, foldSamples_eq_map_iid, law_map,
    PMF.toOuterMeasure_map_apply]
  apply MeasureTheory.OuterMeasure.mono
  intro values h
  exact scanUntil_timeout fuel step done initial values h

end Program
end Stochastic
