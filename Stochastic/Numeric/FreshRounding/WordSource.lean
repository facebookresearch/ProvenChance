-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.FreshRounding.Moments
public import Stochastic.Randomness.EntropyBits
@[expose] public section

namespace Stochastic.FreshRounding

theorem word_countable : Countable UInt64 := by
  let : Finite UInt64 := Finite.of_equiv (Fin UInt64.size) SplitMix.finEquiv.symm
  infer_instance

/-- One machine word supplies one ticket. Only its first `r` low bits are
used, so no short word is expanded into a larger ideal alphabet. -/
def wordTicket (r : Nat) (width : r ≤ 64) (word : UInt64) : Fin (2^r) :=
  EntropyBits.ticket r (by omega) (fun _ : Fin 1 => word)

private def singleWord : UInt64 ≃ EntropyVector.Words 1 where
  toFun word _ := word
  invFun words := words 0
  left_inv _ := rfl
  right_inv words := by
    funext i
    have zero : i = 0 := Fin.eq_zero i
    rw [zero]

private theorem singleWord_law :
    SplitMix.seedProgram.law.map singleWord = (EntropyVector.seedProgram 1).law := by
  ext words
  rw [PairwiseGenerator.map_equiv_apply, SplitMix.seed_mass, EntropyVector.seed_mass, pow_one]

theorem wordTicket_law (r : Nat) (width : r ≤ 64) :
    SplitMix.seedProgram.law.map (wordTicket r width) =
      (Program.uniform (2^r) (by positivity)).law := by
  change SplitMix.seedProgram.law.map (EntropyBits.ticket r width ∘ singleWord) = _
  have transformed := congrArg (fun law : PMF (EntropyVector.Words 1) =>
    law.map (EntropyBits.ticket r (by omega))) singleWord_law
  rw [EntropyBits.ticket_law] at transformed
  simpa only [PMF.map_comp] using transformed

/-- The whole vector has the joint IID ticket law. Uniform one-word
marginals of an arbitrary source do not suffice for this equality. -/
theorem wordTickets_law (r : Nat) (width : r ≤ 64) (n : Nat) :
    (EntropyVector.seedProgram n).law.map (fun words i => wordTicket r width (words i)) =
      (Program.iid n (Program.uniform (2^r) (by positivity))).law := by
  rw [← Program.law_map, EntropyVector.seedProgram, Program.iid_map]
  apply Program.law_iid_congr
  simpa only [Program.law_map] using wordTicket_law r width

/-- The state-dependent interpreter consumes exactly one word per update,
in chronological order, for all widths from zero through sixty-four. -/
def Plan.runWords {State : Type} (plan : Plan State) (r : Nat) (width : r ≤ 64)
    (n : Nat) (initial : State) (source : EntropyVector.Words n) : Result State :=
  plan.runBits r n initial (fun i => wordTicket r width (source i))

theorem Plan.runWords_law {State : Type} (plan : Plan State) (r : Nat) (width : r ≤ 64)
    (n : Nat) (initial : State) :
    (EntropyVector.seedProgram n).law.map (plan.runWords r width n initial) =
      (plan.bitsProgram r n initial).law := by
  have tickets := congrArg (fun law : PMF (Fin n → Fin (2^r)) =>
    law.map (plan.runBits r n initial)) (wordTickets_law r width n)
  have runLaw : (Program.iid n (Program.uniform (2^r) (by positivity))).law.map
      (plan.runBits r n initial) = (plan.bitsProgram r n initial).law := by
    rw [← Program.law_map, plan.runBits_program]
  rw [runLaw] at tickets
  change (EntropyVector.seedProgram n).law.map
    (fun words => plan.runBits r n initial (fun i => wordTicket r width (words i))) = _
  simpa only [PMF.map_comp, Function.comp_def] using tickets

/-- A statistical guarantee for the actual word-driven, adaptive update.
The `n*G/2^r` term retains the finite-ticket bias. Freshness is the explicit
joint word reference law, rather than a claim about a physical entropy API. -/
theorem Plan.runWords_error_probability {State : Type} (plan : Plan State)
    (r : Nat) (width : r ≤ 64) (G : ℝ) (nonnegative : 0 ≤ G)
    (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G) (n : Nat) (initial : State)
    (t : ℝ) (positive : 0 < t) :
    (EntropyVector.seedProgram n).law.toMeasure.real
      {source | t + (n : ℝ)*G/(2^r : ℝ) ≤ |((plan.runWords r width n initial source).total : ℝ)|} ≤
        (n : ℝ)*G^2/(4*t^2) := by
  let : Countable UInt64 := word_countable
  have bound := plan.runBits_error_probability r G nonnegative gap n initial t positive
  have mapped := congrArg (fun law : PMF (Fin n → Fin (2^r)) =>
      law.toMeasure.real {source | t + (n : ℝ)*G/(2^r : ℝ) ≤
        |((plan.runBits r n initial source).total : ℝ)|}) (wordTickets_law r width n)
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    MeasureTheory.Measure.real, MeasureTheory.Measure.map_apply (measurable_of_countable _)
      (Set.to_countable _).measurableSet] at mapped
  simpa only [Plan.runWords, Set.preimage, Set.mem_ofPred_eq, MeasureTheory.Measure.real]
    using mapped.le.trans bound

end Stochastic.FreshRounding
