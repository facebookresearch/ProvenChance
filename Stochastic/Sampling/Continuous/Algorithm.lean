-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Continuous.Distribution
public import Stochastic.Sampling.Continuous.Uniform
@[expose] public section

namespace Stochastic.ContinuousSampling
universe u v w

/-- One syntax supports typed finite and continuous-distribution draws, deterministic Float
code, adaptive branches, pattern bindings and bounded loops through Lean do. -/
inductive Algorithm (α : Type u) where
  | pure (value : α)
  | sample (distribution : Distribution) (next : Float → Algorithm α)
  | uniform (count : Nat) (plan : UniformPlan count) (next : Fin count → Algorithm α)

namespace Algorithm
variable {α : Type u} {β : Type v} {γ : Type w}

def bind (program : Algorithm α) (next : α → Algorithm β) : Algorithm β :=
  match program with
  | .pure value => next value
  | .sample distribution continuation =>
      .sample distribution (fun value => bind (continuation value) next)
  | .uniform count plan continuation =>
      .uniform count plan (fun value => bind (continuation value) next)

def map (f : α → β) (program : Algorithm α) : Algorithm β :=
  program.bind (fun value => .pure (f value))

instance : Monad Algorithm where
  pure := .pure
  bind := bind
  map := map

@[simp] theorem pure_bind (value : α) (next : α → Algorithm β) :
    (Algorithm.pure value).bind next = next value := rfl

@[simp] theorem sample_bind (distribution : Distribution) (continuation : Float → Algorithm α)
    (next : α → Algorithm β) :
    (Algorithm.sample distribution continuation).bind next =
      .sample distribution (fun value => (continuation value).bind next) := rfl

@[simp] theorem uniform_bind (count : Nat) (plan : UniformPlan count)
    (continuation : Fin count → Algorithm α) (next : α → Algorithm β) :
    (Algorithm.uniform count plan continuation).bind next =
      .uniform count plan (fun value => (continuation value).bind next) := rfl

@[simp] theorem bind_pure (program : Algorithm α) : program.bind Algorithm.pure = program := by
  induction program with
  | pure value => rfl
  | sample distribution continuation ih =>
      simp only [sample_bind]
      congr 1
      funext value
      exact ih value
  | uniform count plan continuation ih =>
      simp only [uniform_bind]
      congr 1
      funext value
      exact ih value

theorem bind_assoc (program : Algorithm α) (next : α → Algorithm β) (last : β → Algorithm γ) :
    (program.bind next).bind last = program.bind (fun value => (next value).bind last) := by
  induction program with
  | pure value => rfl
  | sample distribution continuation ih =>
      simp only [sample_bind]
      congr 1
      funext value
      exact ih value
  | uniform count plan continuation ih =>
      simp only [uniform_bind]
      congr 1
      funext value
      exact ih value

instance : LawfulMonad Algorithm := LawfulMonad.mk'
  (bind_pure_comp := fun _ _ => rfl)
  (id_map := bind_pure)
  (pure_bind := pure_bind)
  (bind_assoc := bind_assoc)

def draw (distribution : Distribution) : Algorithm Float := .sample distribution .pure

def drawUniform {count : Nat} (plan : UniformPlan count) : Algorithm (Fin count) :=
  .uniform count plan .pure

def compile : Algorithm α → Program α
  | .pure value => .pure value
  | .sample distribution next => distribution.program.bind (fun value => compile (next value))
  | .uniform _ plan next => plan.program.bind (fun value => compile (next value))

noncomputable def idealLaw : Algorithm α → PMF α
  | .pure value => .pure value
  | .sample distribution next => distribution.idealLaw.bind (fun value => idealLaw (next value))
  | .uniform _ plan next => plan.idealLaw.bind (fun value => idealLaw (next value))

end Algorithm
end Stochastic.ContinuousSampling

syntax "ieeeSample[" term "]" : term
macro_rules
  | `(ieeeSample[$distribution]) => `(Stochastic.ContinuousSampling.Algorithm.draw $distribution)

syntax "finiteSample[" term "]" : term
macro_rules
  | `(finiteSample[$plan]) => `(Stochastic.ContinuousSampling.Algorithm.drawUniform $plan)
