-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Certified
public import Stochastic.Optimization

@[expose] public section

namespace Stochastic.Sampler

open MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass β]

/-- The finite law of an adapted sequence of measurable transition kernels. -/
noncomputable def iterateLaw (step : Nat → α → Probability α)
    (hm : ∀ n, Measurable (fun a => (step n a).measure)) (initial : Probability α) :
    Nat → Probability α
  | 0 => initial
  | n+1 => (iterateLaw step hm initial n).bind (step n) (hm n)

/-- Conditional couplings compose at every finite horizon. This recursive
certificate is used only in proofs; `iterate` supplies forward native code. -/
def iterationCertificate (step : Nat → α → Probability α)
    (hm : ∀ n, Measurable (fun a => (step n a).measure)) (initial : Probability α)
    (relation : α → β → Prop) (start : Sampler initial relation)
    (next : ∀ n, Continuation (step n) relation relation) :
    (n : Nat) → Sampler (iterateLaw step hm initial n) relation
  | 0 => start
  | n+1 => (iterationCertificate step hm initial relation start next n).bind
      (step n) (hm n) relation start.measurable_relation (next n)

theorem iterationCertificate_program (step : Nat → α → Probability α)
    (hm : ∀ n, Measurable (fun a => (step n a).measure)) (initial : Probability α)
    (relation : α → β → Prop) (start : Sampler initial relation)
    (next : ∀ n, Continuation (step n) relation relation) (n : Nat) :
    (iterationCertificate step hm initial relation start next n).program =
      start.program.bind (fun b => Optimization.iterate (fun k b => (next k).program b)
        (fun _ _ b => b) n b) := by
  induction n with
  | zero =>
    simp only [iterationCertificate, Optimization.iterate_zero, Program.bind_pure]
  | succ n ih =>
    change (iterationCertificate step hm initial relation start next n).program.bind
      (next n).program = _
    rw [ih, Program.bind_assoc]
    congr 1
    funext b
    rw [Optimization.iterate_succ]
    congr 1
    funext value
    exact (Program.map_id _).symm

/-- A complete finite adaptive sampler with forward state threading. Its
native implementation keeps only the current state and remaining horizon;
the conditional laws and coupling certificates erase before execution. -/
@[macro_inline] def iterate (step : Nat → α → Probability α)
    (hm : ∀ n, Measurable (fun a => (step n a).measure)) (initial : Probability α)
    (relation : α → β → Prop) (start : Sampler initial relation)
    (next : ∀ n, Continuation (step n) relation relation) (n : Nat) :
    Sampler (iterateLaw step hm initial n) relation where
  program := start.program.bind (fun b => Optimization.iterate (fun k b => (next k).program b)
    (fun _ _ b => b) n b)
  measurable_relation := start.measurable_relation
  certificate := by
    rw [← iterationCertificate_program step hm initial relation start next n]
    exact (iterationCertificate step hm initial relation start next n).certificate

end Stochastic.Sampler
