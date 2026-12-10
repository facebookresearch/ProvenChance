-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRFixedLaw

@[expose] public section

/-! The counterexample concerns the rational value of the executed stored
binary64 result, not a separate real-number recurrence. Its mean squared
error is quadratic in the number of fixed blocks, and a linear error occurs
with probability at least one third. -/

namespace Stochastic.SRFixedInput

open MeasureTheory
open Numeric.SRIEEE
open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem evaluate_wins {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    evaluate horizon source = some (small (2*wins horizon source)) := by
  exact (evaluate_eq horizon source).trans
    (congrArg (fun w : Nat => some (small (2*w))) (wins_eq horizon source).symm)

theorem evaluate_rat {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    (evaluate horizon source).bind Model.toRat? =
      some ((base : ℚ)+2*(wins horizon source : ℚ)) := by
  have hw := wins_le horizon source
  have ho : 2*wins horizon source < base := by
    change B ≤ 1073741824 at horizon
    change 2*wins horizon source < 4503599627370496
    omega
  rw [evaluate_wins]
  change Model.toRat? (small (2*wins horizon source)) = _
  rw [small_rat _ ho]
  congr 1
  push_cast
  ring

def rationalError {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) : ℚ :=
  2*(wins horizon source : ℚ)-(B : ℚ)

theorem rationalError_cast {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    (rationalError horizon source : ℝ) = roundingError horizon source := by
  unfold rationalError roundingError
  push_cast
  rfl

theorem executed_error {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    (evaluate horizon source).bind (fun output =>
      (Model.toRat? output).map (fun value => value-((base : ℚ)+(B : ℚ)))) =
      some (rationalError horizon source) := by
  have hmap : ((evaluate horizon source).bind Model.toRat?).map
      (fun value => value-((base : ℚ)+(B : ℚ))) =
      (evaluate horizon source).bind (fun output =>
        (Model.toRat? output).map (fun value => value-((base : ℚ)+(B : ℚ)))) :=
    Option.map_bind
  rw [← hmap,evaluate_rat]
  simp only [Option.map_some,rationalError]
  congr 1
  ring

def exactInputValues (B : Nat) : List ℚ :=
  (List.replicate B [1/2,1/2,(base : ℚ),-(base : ℚ)]).flatten

theorem exactInputValues_sum (B : Nat) : (exactInputValues B).sum = (B : ℚ) := by
  induction B with
  | zero => simp only [exactInputValues,List.replicate_zero,List.flatten_nil,List.sum_nil,Nat.cast_zero]
  | succ B ih =>
    simp only [exactInputValues,List.replicate_succ,List.flatten_cons,List.sum_append,
      List.sum_cons,List.sum_nil]
    change (1/2+(1/2+((base : ℚ)+(-(base : ℚ)+0))))+(exactInputValues B).sum = _
    rw [ih,Nat.cast_add,Nat.cast_one]
    ring

noncomputable def linearLoss {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) : ℝ :=
  if roundingError horizon source ≤ -(B : ℝ)/4 then 1 else 0

theorem linearLoss_probability {B : Nat} (horizon : B ≤ 2^30) :
    (EntropyVector.seedProgram 1).expect (linearLoss horizon) =
      (EntropyVector.seedProgram 1).law.toMeasure.real
        {source | roundingError horizon source ≤ -(B : ℝ)/4} := by
  have hm : Measurable (roundingError horizon) := by
    have he : (fun source : EntropyVector.Words 1 =>
        roundingError horizon (fun _ => source 0)) = roundingError horizon := by
      funext source
      apply congrArg (roundingError horizon)
      funext i
      exact congrArg source (Subsingleton.elim (0 : Fin 1) i)
    rw [← he]
    exact (Measurable.of_discrete (f := fun word : UInt64 =>
      roundingError horizon (fun _ => word))).comp (measurable_pi_apply 0)
  have hs := measurableSet_le hm (measurable_const (a := -(B : ℝ)/4))
  have hf : linearLoss horizon =
      {source | roundingError horizon source ≤ -(B : ℝ)/4}.indicator (fun _ => (1 : ℝ)) := by
    funext source
    simp only [linearLoss,Set.indicator_apply,Set.mem_ofPred_eq]
  rw [Program.expect_eq_integral,hf,integral_indicator_const 1 hs]
  simp only [smul_eq_mul,mul_one]

theorem linear_error_probability {B : Nat} (horizon : B ≤ 2^30) (hB : 0 < B) :
    (1 : ℝ)/3 ≤ (EntropyVector.seedProgram 1).law.toMeasure.real
      {source | roundingError horizon source ≤ -(B : ℝ)/4} := by
  have hp : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpoint (source : EntropyVector.Words 1) :
      -roundingError horizon source ≤ (B : ℝ)/4+3*(B : ℝ)/4*linearLoss horizon source := by
    have he := error_bounds horizon source
    unfold linearLoss
    split_ifs with h
    · linarith
    · have hn := lt_of_not_ge h
      linarith
  have h := (EntropyVector.seedProgram 1).expect_mono hpoint
  rw [Program.expect_neg,error_mean,Program.expect_add,Program.expect_const,Program.expect_mul,
    linearLoss_probability] at h
  nlinarith

end Stochastic.SRFixedInput
