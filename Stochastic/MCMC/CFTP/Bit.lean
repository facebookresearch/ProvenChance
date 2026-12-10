-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Budget
public import Stochastic.Sampling.Speculative.Bounded
public import Stochastic.Sampling.BitWordRefinement
@[expose] public section

namespace Stochastic.CFTP
open scoped ENNReal

/-- Static bit capacity adds one draw budget per older transition. Actual
consumption stops at the first coalescing composition or exhausted draw. -/
def bitBudget (fuel : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bitBudget fuel n + fuel

theorem bitBudget_eq (fuel n : Nat) : bitBudget fuel n = n*fuel := by
  induction n with
  | zero => simp only [bitBudget,Nat.zero_mul]
  | succ n ih => rw [bitBudget,ih,Nat.succ_mul]

/-- A DDG failure remains failure. Cached composition retains every sampled
map and always prepends the older map on the right. -/
def cachedSampler {N L fuel : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (draw : BitProgram (Option (Fin L)) fuel) :
    (n : Nat) → StateMap N → BitProgram (Option (Fin N)) (bitBudget fuel n)
  | 0,_ => .pure none
  | n+1,recent => BitProgram.bind draw (fun choice =>
      match choice with
      | none => .pure none
      | some i =>
        let next := recent.prepend (images i)
        match next.collapse positive with
        | some output => .pure (some output)
        | none => cachedSampler positive images draw n next)

noncomputable def cachedSamplerLaw {N L fuel : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (draw : BitProgram (Option (Fin L)) fuel)
    (n : Nat) (recent : StateMap N) : PMF (Option (Fin N)) :=
  (BitProgram.program (cachedSampler positive images draw n recent)).law

theorem cachedSamplerLaw_zero {N L fuel : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (draw : BitProgram (Option (Fin L)) fuel)
    (recent : StateMap N) : cachedSamplerLaw positive images draw 0 recent = PMF.pure none := rfl

theorem bit_pure_law {α : Type} {n : Nat} (value : α) :
    (BitProgram.program (BitProgram.pure (n := n) value)).law = PMF.pure value := by
  simp only [BitProgram.program,BitProgram.evaluation,Program.map_pure,Program.law_pure]

theorem cachedSamplerLaw_step {N L fuel : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (draw : BitProgram (Option (Fin L)) fuel)
    (n : Nat) (recent : StateMap N) :
    cachedSamplerLaw positive images draw (n+1) recent =
      (BitProgram.program draw).law.bind (fun choice =>
        match choice with
        | none => PMF.pure none
        | some i =>
          match (recent.prepend (images i)).collapse positive with
          | some output => PMF.pure (some output)
          | none => cachedSamplerLaw positive images draw n (recent.prepend (images i))) := by
  unfold cachedSamplerLaw
  simp only [cachedSampler,bitBudget]
  rw [BitProgram.program_bind,Program.law_bind]
  apply congrArg (BitProgram.program draw).law.bind
  funext choice
  cases choice with
  | none => exact bit_pure_law none
  | some i =>
    dsimp only
    cases (recent.prepend (images i)).collapse positive with
    | none => rfl
    | some output => exact bit_pure_law (some output)

/-- A repeated sampler pays the draw error once per possible transition,
rather than once per state or outcome. The reference is the implemented
PMF stopping loop and includes its failure outcome. -/
theorem cachedSampler_approximation {N L fuel : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (draw : BitProgram (Option (Fin L)) fuel)
    (choices : PMF (Fin L)) (slack : ENNReal)
    (drawLaw : LawApproximation (BitProgram.program draw).law (choices.map some) 1 slack)
    (n : Nat) (recent : StateMap N) :
    LawApproximation (cachedSamplerLaw positive images draw n recent)
      (cachedLaw positive (choices.map images) n recent) 1 ((n : ENNReal)*slack) := by
  induction n generalizing recent with
  | zero =>
    rw [cachedSamplerLaw_zero,cachedLaw_zero,Nat.cast_zero,zero_mul]
    exact LawApproximation.exact _
  | succ n ih =>
    let native : Option (Fin L) → PMF (Option (Fin N)) := fun choice =>
      match choice with
      | none => PMF.pure none
      | some i =>
        match (recent.prepend (images i)).collapse positive with
        | some output => PMF.pure (some output)
        | none => cachedSamplerLaw positive images draw n (recent.prepend (images i))
    let reference : Option (Fin L) → PMF (Option (Fin N)) := fun choice =>
      match choice with
      | none => PMF.pure none
      | some i =>
        match (recent.prepend (images i)).collapse positive with
        | some output => PMF.pure (some output)
        | none => cachedLaw positive (choices.map images) n (recent.prepend (images i))
    have hn : ∀ choice, LawApproximation (native choice) (reference choice) 1 ((n : ENNReal)*slack) := by
      intro choice
      cases choice with
      | none => exact Speculative.exact_with_slack _ _
      | some i =>
        dsimp only [native,reference]
        cases hc : (recent.prepend (images i)).collapse positive with
        | none => simpa only [hc] using ih (recent.prepend (images i))
        | some output => simpa only [hc] using Speculative.exact_with_slack (PMF.pure (some output)) ((n : ENNReal)*slack)
    have he : (choices.map some).bind reference = cachedLaw positive (choices.map images) (n+1) recent := by
      rw [PMF.bind_map,cachedLaw_step,PMF.bind_map]
      rfl
    have ha : cachedSamplerLaw positive images draw (n+1) recent = (BitProgram.program draw).law.bind native :=
      cachedSamplerLaw_step positive images draw n recent
    rw [ha,← he]
    have h := LawApproximation.bind_finite drawLaw hn
    have hs : slack+(n : ENNReal)*slack = ((n+1 : Nat) : ENNReal)*slack := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    rw [hs] at h
    exact h

/-- The complete finite-word interpretation includes output and actual cost.
Unused suffix bits remain available to the caller's source buffer. -/
theorem cachedSampler_word_law {N L fuel w : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (draw : BitProgram (Option (Fin L)) fuel)
    (n : Nat) (recent : StateMap N) (capacity : bitBudget fuel n ≤ w*64) :
    (EntropyVector.seedProgram w).law.map
      (BitProgram.fromWords (cachedSampler positive images draw n recent) capacity) =
      (BitProgram.evaluation (cachedSampler positive images draw n recent)).law :=
  BitProgram.word_law _ _

end Stochastic.CFTP
