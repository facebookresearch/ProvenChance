-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.GlobalModel
public import Stochastic.Watermark.Window.Distribution
@[expose] public section
namespace Stochastic.WatermarkWindow

/-- Restrict only the admitted time addresses; the executed algorithm still
uses the original complete key function on contexts and natural times. -/
def restricted {C H : Nat} {Word : Type} (oracle : Fin C ⊕ Nat → Word) : Fin C ⊕ Fin H → Word
  | .inl point => oracle (.inl point)
  | .inr time => oracle (.inr time.val)

/-- The entire executed globally deduplicated state has the independent-word
model law under proved fixed tuple laws for the checked address horizon. -/
theorem global_state_law {C B : Nat} {Token Ω : Type} (hB : 0<B) (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Fin B → Token)
    (source : PMF Ω) (key : Ω → Fin C ⊕ Nat → Fin B)
    (tuples : ∀ (t : Nat) (points : Fin t → Fin C ⊕ Fin H), Function.Injective points → t≤H →
      source.map (fun seed i => restricted (key seed) (points i))=(FinitePolynomial.seedProgram B hB t).law) :
    source.map (fun seed => globalRun window context kernel (key seed) H 0 initial)=
      modelState window context kernel (uniformLaw B hB) H initial := by
  have traceLaw := OracleProgram.fresh_trace_law_of_uniform_tuples hB
    (globalProgram H window context kernel H 0 (by omega) initial) H
    (globalProgram_within H window context kernel H 0 (by omega) initial)
    (globalProgram_initial_fresh H window context kernel) source
    (fun seed => restricted (key seed)) tuples
  have stateLaw := congrArg (fun law : PMF (List ((Fin C ⊕ Fin H) × Fin B) × State (Fin C) Token) =>
    law.map Prod.snd) traceLaw
  rw [globalProgram_fresh_model] at stateLaw
  simp only [PMF.map_comp,Function.comp_def,← OracleProgram.run_eq_trace_value] at stateLaw
  have same : (fun seed => (globalProgram H window context kernel H 0 (by omega) initial).run
      (restricted (key seed)))=(fun seed => globalRun window context kernel (key seed) H 0 initial) := by
    funext seed
    exact globalProgram_run H window context kernel (key seed) H 0 (by omega) initial
  rw [same] at stateLaw
  exact stateLaw

/-- Complete token-history law of the independent context-conditioned kernel. -/
noncomputable def modelOutput {Context Token Word : Type} [DecidableEq Context]
    (H window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (replyLaw : PMF Word) : PMF (List Token) :=
  (modelState window context kernel replyLaw H initial).map State.history

theorem global_output_law {C B : Nat} {Token Ω : Type} (hB : 0<B) (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Fin B → Token)
    (source : PMF Ω) (key : Ω → Fin C ⊕ Nat → Fin B)
    (tuples : ∀ (t : Nat) (points : Fin t → Fin C ⊕ Fin H), Function.Injective points → t≤H →
      source.map (fun seed i => restricted (key seed) (points i))=(FinitePolynomial.seedProgram B hB t).law) :
    source.map (fun seed => globalOutput H window context kernel (key seed))=
      modelOutput H window context kernel (uniformLaw B hB) := by
  have law := congrArg (fun law : PMF (State (Fin C) Token) => law.map State.history)
    (global_state_law hB H window context kernel source key tuples)
  simpa only [PMF.map_comp,Function.comp_def,globalOutput,modelOutput] using law

/-- All-event error of the actual bounded-cache generator against its
independent-word model is the actual evicted-context-repeat probability. -/
theorem window_model_bound {C B : Nat} {Token Ω : Type} (hB : 0<B) (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Fin B → Token)
    (source : PMF Ω) (key : Ω → Fin C ⊕ Nat → Fin B)
    (tuples : ∀ (t : Nat) (points : Fin t → Fin C ⊕ Fin H), Function.Injective points → t≤H →
      source.map (fun seed i => restricted (key seed) (points i))=(FinitePolynomial.seedProgram B hB t).law) :
    LawApproximation (source.map (fun seed => output H window context kernel (key seed)))
      (modelOutput H window context kernel (uniformLaw B hB)) 1
      (source.toOuterMeasure {seed | escape H window context kernel (key seed)=true}) := by
  rw [← global_output_law hB H window context kernel source key tuples]
  exact output_approximation H window context kernel source key

end Stochastic.WatermarkWindow
