-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Runtime
public import Stochastic.Mean
public import Stochastic.Numeric

@[expose] public section

namespace Stochastic.Verification.Machine

inductive Binary where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def Binary.apply : Binary → Float → Float → Float
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

/-- A finite arithmetic/sampling source language. Constants and inputs have
Lean 4.36's IEEE model; samples use the project's actual rejection protocol. -/
inductive Source (m : Nat) where
  | constant (value : Float)
  | input (index : Fin m)
  | sample
  | binary (op : Binary) (left right : Source m)
  deriving DecidableEq, Repr

def denote {m : Nat} (hm : 0 < m) (data : Fin m → Float) : Source m → Program Float
  | .constant value => .pure value
  | .input index => .pure (data index)
  | .sample => (Program.uniform m hm).map data
  | .binary op a b => (denote hm data a).bind fun x =>
      (denote hm data b).map (op.apply x)

inductive Instruction (m : Nat) where
  | push (value : Float)
  | input (index : Fin m)
  | sample
  | binary (op : Binary)
  deriving DecidableEq, Repr

structure State where
  stack : List Float
  generator : Generator
  deriving DecidableEq, Repr

inductive Error where
  | underflow
  | sampling (error : SamplingError)
  deriving DecidableEq, Repr

def step {m : Nat} (hm : 0 < m) (data : Fin m → Float) (attempts : Nat)
    (instruction : Instruction m) (state : State) : Except Error State :=
  match instruction with
  | .push value => .ok ⟨value :: state.stack, state.generator⟩
  | .input index => .ok ⟨data index :: state.stack, state.generator⟩
  | .sample =>
      match state.generator.sampleFin m hm attempts with
      | .error e => .error (.sampling e)
      | .ok (index, generator) => .ok ⟨data index :: state.stack, generator⟩
  | .binary op =>
      match state.stack with
      | right :: left :: rest => .ok ⟨op.apply left right :: rest, state.generator⟩
      | _ => .error .underflow

def run {m : Nat} (hm : 0 < m) (data : Fin m → Float) (attempts : Nat) :
    List (Instruction m) → State → Except Error State
  | [], state => .ok state
  | instruction :: code, state =>
      match step hm data attempts instruction state with
      | .error e => .error e
      | .ok next => run hm data attempts code next

/-- Continuation-style code generation emits each instruction once and avoids
quadratic repeated list concatenation on large expression trees. -/
def compileOnto {m : Nat} : Source m → List (Instruction m) → List (Instruction m)
  | .constant value, tail => .push value :: tail
  | .input index, tail => .input index :: tail
  | .sample, tail => .sample :: tail
  | .binary op a b, tail => compileOnto a (compileOnto b (.binary op :: tail))

def compile {m : Nat} (source : Source m) : List (Instruction m) := compileOnto source []

/-- The compiler preserves the actual source interpreter, arithmetic order,
draw order, rejection failures and resulting generator state. It does not
assume algebraic laws for floating-point operations. -/
theorem compileOnto_correct {m : Nat} (hm : 0 < m) (data : Fin m → Float) (attempts : Nat)
    (source : Source m) (tail : List (Instruction m)) (stack : List Float) (generator : Generator) :
    run hm data attempts (compileOnto source tail) ⟨stack, generator⟩ =
      match (denote hm data source).run generator attempts with
      | .error e => .error (.sampling e)
      | .ok (value, next) => run hm data attempts tail ⟨value :: stack, next⟩ := by
  induction source generalizing tail stack generator with
  | constant value => rfl
  | input index => rfl
  | sample =>
      simp only [compileOnto, denote, Program.run_map, Program.uniform, Program.run, run, step]
      cases generator.sampleFin m hm attempts with
      | error e => rfl
      | ok pair => cases pair; rfl
  | binary op a b ha hb =>
      simp only [compileOnto, denote, Program.run_bind, Program.run_map]
      rw [ha]
      cases hx : (denote hm data a).run generator attempts with
      | error e => rfl
      | ok pair =>
          rcases pair with ⟨x, next⟩
          simp only []
          rw [hb]
          cases hy : (denote hm data b).run next attempts with
          | error e => rfl
          | ok pair => cases pair; rfl

theorem compile_correct {m : Nat} (hm : 0 < m) (data : Fin m → Float) (attempts : Nat)
    (source : Source m) (generator : Generator) :
    run hm data attempts (compile source) ⟨[], generator⟩ =
      match (denote hm data source).run generator attempts with
      | .error e => .error (.sampling e)
      | .ok (value, next) => .ok ⟨[value], next⟩ :=
  compileOnto_correct hm data attempts source [] [] generator

def sumSource (m : Nat) : Nat → Source m
  | 0 => .constant 0.0
  | n+1 => .binary .add (sumSource m n) .sample

def meanSource (m n : Nat) : Source m :=
  .binary .div (sumSource m n) (.constant n.toFloat)

theorem foldSamples_snoc {α β : Type*} (p : Program β) (f : α → β → α) (n : Nat) (initial : α) :
    Program.foldSamples (n+1) p f initial =
      (Program.foldSamples n p f initial).bind (fun total => p.map (f total)) := by
  induction n generalizing initial with
  | zero => simp only [Program.foldSamples, Program.pure_bind]; rfl
  | succ n ih =>
      change (p.bind fun a => Program.foldSamples (n+1) p f (f initial a)) =
        (p.bind fun a => Program.foldSamples n p f (f initial a)).bind (fun total => p.map (f total))
      rw [Program.bind_assoc]
      congr 1
      funext a
      exact ih (f initial a)

theorem sumSource_denote (m : Nat) (hm : 0 < m) (data : Fin m → Float) (n : Nat) :
    denote hm data (sumSource m n) =
      Program.foldSamples n (Program.uniform m hm) (fun total i => total+data i) 0.0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumSource, denote, ih, Binary.apply, foldSamples_snoc, Program.map_comp]
      rfl

/-- The compiled mean is the existing streaming estimator, including the
order of every IEEE addition. This links execution witnesses to the real
runner's source algorithm. -/
theorem meanSource_denote (m : Nat) (hm : 0 < m) (data : Fin m → Float) (n : Nat) (hn : 0 < n) :
    denote hm data (meanSource m n) = sampleMean MeanOps.floating n hn m hm data := by
  simp only [meanSource, denote, sumSource_denote, Binary.apply, Program.map, Program.pure_bind]
  rfl

/-- Every state in a successful execution certificate must be finite. This
excludes unspecified native NaN payloads from bit-level correspondence. -/
def finiteState (state : State) : Bool :=
  state.stack.all (fun x => (Numeric.rationalValue x).isSome)

def checkTrace {m : Nat} (hm : 0 < m) (data : Fin m → Float) (attempts : Nat) :
    List (Instruction m) → State → List State → State → Bool
  | [], state, [], final => decide (state = final) && finiteState final
  | instruction :: code, state, next :: states, final =>
      decide (step hm data attempts instruction state = .ok next) && finiteState next &&
        checkTrace hm data attempts code next states final
  | _, _, _, _ => false

theorem checkTrace_sound {m : Nat} (hm : 0 < m) (data : Fin m → Float) (attempts : Nat)
    (code : List (Instruction m)) (initial : State) (states : List State) (final : State)
    (h : checkTrace hm data attempts code initial states final = true) :
    run hm data attempts code initial = .ok final := by
  induction code generalizing initial states with
  | nil =>
      cases states with
      | nil =>
          simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at h
          rw [run, h.1]
      | cons state rest => contradiction
  | cons instruction code ih =>
      cases states with
      | nil => contradiction
      | cons next states =>
          simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at h
          rw [run, h.1.1]
          exact ih next states h.2

theorem sourceTrace_sound {m : Nat} (hm : 0 < m) (data : Fin m → Float) (attempts : Nat)
    (source : Source m) (seed : Generator) (states : List State) (value : Float) (final : Generator)
    (h : checkTrace hm data attempts (compile source) ⟨[], seed⟩ states ⟨[value], final⟩ = true) :
    (denote hm data source).run seed attempts = .ok (value, final) := by
  have hr := checkTrace_sound hm data attempts (compile source) ⟨[], seed⟩ states ⟨[value], final⟩ h
  rw [compile_correct] at hr
  cases hc : (denote hm data source).run seed attempts with
  | error _ =>
      simp only [hc] at hr
      contradiction
  | ok pair =>
      rcases pair with ⟨actual, next⟩
      simp only [hc, Except.ok.injEq, State.mk.injEq, List.cons.injEq] at hr
      rcases hr with ⟨⟨rfl, _⟩, rfl⟩
      rfl

end Stochastic.Verification.Machine
