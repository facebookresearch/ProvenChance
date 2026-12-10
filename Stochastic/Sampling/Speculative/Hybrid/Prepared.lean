-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Gumbel.Source
@[expose] public section
namespace Stochastic.Speculative
open MeasureTheory

/-- The same API admits all checked nonnegative stored weights. Ordinary
positive draft weights use the certified Gumbel proposal; zeros and weights
outside its numerical range use the exact cached-DDG proposal instead. -/
structure HybridPlan {n : Nat} (target draft : Vector Float (n+1)) where
  plan : FloatPlan target draft
  gumbel : Option (GumbelWeights.Profile n)
  weights_match : ∀ profile ∈ gumbel,profile.weights=draft

def prepareHybrid {n : Nat} (target draft : Vector Float (n+1)) (fuel : Nat) :
    Option (HybridPlan target draft) :=
  match prepareFloat target draft fuel with
  | none => none
  | some plan =>
    match h : GumbelWeights.prepare draft with
    | .error _ => some ⟨plan,none,by simp⟩
    | .ok profile => some ⟨plan,some profile,by
        intro other member
        have same : other=profile := (Option.some.inj (Option.mem_def.mp member)).symm
        subst other
        unfold GumbelWeights.prepare at h
        split at h
        · split at h
          · exact (Except.ok.inj h).symm ▸ rfl
          · contradiction
        · contradiction⟩

def HybridPlan.error {n : Nat} {target draft : Vector Float (n+1)}
    (hybrid : HybridPlan target draft) : ℚ :=
  match hybrid.gumbel with
  | none => budgetError (n+1) hybrid.plan.fuel
  | some profile => profile.speculativeError hybrid.plan.fuel

noncomputable def HybridPlan.outputLaw {n : Nat} {target draft : Vector Float (n+1)}
    (hybrid : HybridPlan target draft) : PMF (Option (Fin (n+1))) :=
  match hybrid.gumbel with
  | none => (EntropyVector.seedProgram (2*hybrid.plan.toPlan.words)).law.map
      (fun words => (hybrid.plan.toPlan.runDualWords words).1.map Outcome.output)
  | some profile => hybrid.plan.toPlan.gumbelOutputLaw profile.preparedScores

theorem HybridPlan.output_tv {n : Nat} {target draft : Vector Float (n+1)}
    (hybrid : HybridPlan target draft) :
    tvDist hybrid.outputLaw.toMeasure (hybrid.plan.pair.target.pmf.map some).toMeasure/2≤
      (hybrid.error : ℝ) := by
  cases mode : hybrid.gumbel with
  | none =>
      simpa only [HybridPlan.outputLaw,HybridPlan.error,mode] using hybrid.plan.toPlan.dual_output_tv
  | some profile =>
      have weights : profile.weights=draft := hybrid.weights_match profile (by rw [mode];rfl)
      cases weights
      simpa only [HybridPlan.outputLaw,HybridPlan.error,mode] using profile.speculative_output_tv hybrid.plan

def HybridPlan.fromSource {n : Nat} {target draft : Vector Float (n+1)}
    (hybrid : HybridPlan target draft) (reader : USize → IO ByteArray) :
    IO (Option (Outcome (n+1)) × Nat) :=
  match hybrid.gumbel with
  | none => hybrid.plan.toPlan.fromDualWholeSource reader
  | some profile => hybrid.plan.toPlan.gumbelFromWholeSource profile.preparedScores reader

def hybridFromStoredSource {n : Nat} (target draft : Vector Float (n+1)) (fuel : Nat)
    (reader : USize → IO ByteArray) : IO (Option (Outcome (n+1)) × Nat) := do
  match prepareHybrid target draft fuel with
  | none => throw (IO.userError "Invalid speculative stored weights or resources")
  | some hybrid => hybrid.fromSource reader

end Stochastic.Speculative
