-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Continuous.Reader
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ContinuousSampling.Algorithm
open scoped ENNReal
variable {α : Type*}

/-- The entire checked replay has the compiled program's law under the
reference law of fresh four-word chunks, including adaptive branches that
leave part of their entropy budget unused. -/
theorem replay_law {program : Algorithm α} {count : Nat} (h : Budget program count) :
    (Program.iid count (EntropyVector.seedProgram 4)).law.map (replay program count h) =
      (compile program).law := by
  induction h with
  | pure value budget =>
      have hp : replay (.pure value) budget (Budget.pure value budget) =
          Function.const (Chunks budget) value := by
        funext chunks
        exact replay_pure value budget chunks
      rw [hp]
      exact PMF.map_const (Program.iid budget (EntropyVector.seedProgram 4)).law value
  | sample distribution next budget continuations ih =>
      simp only [Program.iid, Program.law_bind, Program.law_map, PMF.map_bind, PMF.map_comp,
        compile, distribution.program_law, PMF.bind_map]
      congr 1
      funext words
      have hr :
          replay (.sample distribution next) (budget+1)
            (Budget.sample distribution next budget continuations) ∘
              Fin.cons (α := fun _ => EntropyVector.Words 4) words =
          replay (next (distribution.native words)) budget (continuations (distribution.native words)) := by
        funext chunks
        simpa only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ] using
          replay_sample distribution next budget continuations
            (Fin.cons (α := fun _ => EntropyVector.Words 4) words chunks)
      rw [hr]
      exact ih (distribution.native words)
  | uniform size plan next budget continuations ih =>
      simp only [Program.iid,Program.law_bind,Program.law_map,PMF.map_bind,PMF.map_comp,
        compile,plan.program_law,PMF.bind_map]
      congr 1
      funext words
      have hr :
          replay (.uniform size plan next) (budget+1)
            (Budget.uniform size plan next budget continuations) ∘
              Fin.cons (α := fun _ => EntropyVector.Words 4) words =
          replay (next (plan.native words)) budget (continuations (plan.native words)) := by
        funext chunks
        simpa only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ] using
          replay_uniform size plan next budget continuations
            (Fin.cons (α := fun _ => EntropyVector.Words 4) words chunks)
      rw [hr]
      exact ih (plan.native words)

/-- A joint source contract transfers through the actual whole-program replay.
No independence is inferred from marginal word distributions. -/
theorem source_law_approximation {program : Algorithm α} {count : Nat}
    (h : Budget program count) (source : PMF (Chunks count)) (scale slack : ENNReal)
    (hSource : LawApproximation source (Program.iid count (EntropyVector.seedProgram 4)).law
      scale slack) :
    LawApproximation (source.map (replay program count h)) (idealLaw program) scale
      (slack+scale*((count : ENNReal)*ENNReal.ofReal (1/2^128))) := by
  have hm := hSource.map (replay program count h)
  rw [replay_law h] at hm
  simpa only [mul_one] using hm.trans (budget_laws h).1

theorem source_event_bound {program : Algorithm α} {count : Nat}
    (h : Budget program count) (source : PMF (Chunks count)) (scale slack : ENNReal)
    (hSource : LawApproximation source (Program.iid count (EntropyVector.seedProgram 4)).law
      scale slack) (event : Set α) (bound : ENNReal)
    (hbound : (idealLaw program).toOuterMeasure event ≤ bound) :
    (source.map (replay program count h)).toOuterMeasure event ≤
      min 1 (scale*bound+(slack+scale*((count : ENNReal)*ENNReal.ofReal (1/2^128)))) :=
  (source_law_approximation h source scale slack hSource).transfer event hbound

end Stochastic.ContinuousSampling.Algorithm
