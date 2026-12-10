-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness

@[expose] public section

namespace Stochastic.Rejection

open MeasureTheory

def scan (fuel words : Nat) (bound : Nat) (hb : 0 < bound)
    (values : Fin fuel → Fin words) : Option (Fin bound) :=
  match fuel with
  | 0 => none
  | fuel+1 => match decode words bound hb (values 0) with
      | none => scan fuel words bound hb (Fin.tail values)
      | some i => some i

/-- A finite uniform word tape interprets the bounded rejection program. -/
theorem scan_law (fuel words : Nat) (hw : 0 < words) (bound : Nat) (hb : 0 < bound) :
    (Program.iid fuel (Program.uniform words hw)).law.map (scan fuel words bound hb) =
      (bounded fuel words hw bound hb).law := by
  induction fuel with
  | zero =>
    rw [Program.iid, Program.law_pure,
      PMF.pure_map (scan 0 words bound hb) (Fin.elim0 : Fin 0 → Fin words)]
    rfl
  | succ fuel ih =>
    rw [Program.iid, Program.law_bind, PMF.map_bind, bounded, Program.law_bind,
      one, Program.law_map, PMF.bind_map]
    congr 1
    funext word
    rw [Program.law_map, PMF.map_comp]
    cases hd : decode words bound hb word with
    | none =>
      have he : scan (fuel+1) words bound hb ∘ Fin.cons word = scan fuel words bound hb := by
        funext values
        simp [scan, hd]
      rw [he, ih]
      simp only [Function.comp_apply, hd]
    | some i =>
      have he : scan (fuel+1) words bound hb ∘ Fin.cons word =
          Function.const _ (some i) := by
        funext values
        simp [scan, hd]
      rw [he, PMF.map_const]
      simp only [Function.comp_apply, hd, Program.law_pure]

theorem source_law {Ω : Type*} [MeasurableSpace Ω] {words : Nat}
    (source : WordSource Ω words) (fuel bound : Nat) (hb : 0 < bound) :
    source.probability.measure.map
        (fun ω => scan fuel words bound hb (Tape.take fuel (source.stream ω))) =
      (bounded fuel words source.positive bound hb).law.toMeasure := by
  have hf : Measurable (scan fuel words bound hb) := Measurable.of_discrete
  have hp := congrArg (fun μ : Measure (Fin fuel → Fin words) => μ.map (scan fuel words bound hb))
    (source.prefix_law fuel)
  have hprefix : Measurable (fun ω => Tape.take fuel (source.stream ω)) :=
    (Tape.measurable_prefix fuel).comp source.measurable_stream
  rw [Measure.map_map hf hprefix, PMF.toMeasure_map _ _ hf, scan_law] at hp
  simpa only [Function.comp_def] using hp

end Stochastic.Rejection

namespace Stochastic.Generator

def wordSequence {State Word : Type*} (step : State → Word × State)
    (state : State) : Nat → Word
  | 0 => (step state).1
  | n+1 => wordSequence step (step state).2 n

theorem wordSequence_zero {State Word : Type*} (step : State → Word × State)
    (state : State) : wordSequence step state 0 = (step state).1 := rfl

theorem wordSequence_succ {State Word : Type*} (step : State → Word × State)
    (state : State) (n : Nat) :
    wordSequence step state (n+1) = wordSequence step (step state).2 n := rfl

/-- The deterministic word tape produced by an explicit seed. No distributional
property is attached to it without a word-source or law-envelope certificate. -/
def wordAt (g : Generator) : Nat → UInt64 := wordSequence next g

@[simp] theorem wordAt_zero (g : Generator) :
    wordAt g 0 = g.next.1 := wordSequence_zero next g

@[simp] theorem wordAt_succ (g : Generator) (n : Nat) :
    wordAt g (n+1) = wordAt g.next.2 n := wordSequence_succ next g n

/-- The word-tape protocol is the runtime rejection loop, including exhaustion. -/
theorem rejectWith_scan {State : Type*} (nextWord : State → UInt64 × State)
    (g : State) (fuel bound : Nat) (hb : 0 < bound) :
    (rejectWith nextWord UInt64.toNat fuel bound hb ((UInt64.size / bound)*bound) g).toOption.map
        Prod.fst =
      Rejection.scan fuel UInt64.size bound hb
        (fun i => (wordSequence nextWord g i).toFin) := by
  induction fuel generalizing g with
  | zero => rfl
  | succ fuel ih =>
    cases hn : nextWord g with
    | mk word nextState =>
      rw [rejectWith, Rejection.scan]
      simp only [Fin.val_zero, wordSequence_zero, hn, Rejection.decode, UInt64.toFin_val]
      split
      · rfl
      · have ht : Fin.tail (fun i : Fin (fuel+1) => (wordSequence nextWord g i).toFin) =
            (fun i : Fin fuel => (wordSequence nextWord nextState i).toFin) := by
          funext i
          change (wordSequence nextWord g (i.val+1)).toFin = _
          rw [wordSequence_succ, hn]
        rw [ht]
        exact ih nextState

theorem reject_scan (g : Generator) (fuel bound : Nat) (hb : 0 < bound) :
    (g.reject fuel bound hb ((UInt64.size / bound)*bound)).toOption.map Prod.fst =
      Rejection.scan fuel UInt64.size bound hb (fun i => (wordAt g i).toFin) :=
  rejectWith_scan next g fuel bound hb

theorem sampleFin_scan (g : Generator) (fuel bound : Nat) (hb : 0 < bound)
    (hnotSingleton : bound ≠ 1) (hbound : bound ≤ UInt64.size) :
    (g.sampleFin bound hb fuel).toOption.map Prod.fst =
      Rejection.scan fuel UInt64.size bound hb (fun i => (wordAt g i).toFin) := by
  rw [sampleFin, ite_eq_right hnotSingleton, ite_eq_left hbound]
  exact reject_scan g fuel bound hb

end Stochastic.Generator
