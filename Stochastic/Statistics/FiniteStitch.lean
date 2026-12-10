-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Menshov
public import Stochastic.Randomness.PolynomialProcess
public import Stochastic.Statistics.SharpRange
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Executable rational dyadic thresholds for seeded finite streams.
The threshold uses an integer square root and a known range, so computing a
confidence boundary needs neither a population oracle nor floating square
root/logarithm. The same seed is used at every time in every epoch. -/

namespace Stochastic.FiniteStitch

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

inductive Order where
  | pairwise
  | fourWise
  deriving DecidableEq, Repr

def factor : Order → Nat → Nat
  | .pairwise, epoch => (epoch+2)^2
  | .fourWise, _ => 66

def horizon (epoch : Nat) : Nat := 2^(epoch+1)

def threshold (order : Order) (R : ℚ) (D epoch : Nat) : ℚ :=
  R * (Nat.sqrt (factor order epoch * horizon epoch * D) + 1)

def radius (order : Order) (R : ℚ) (D n : Nat) : ℚ :=
  threshold order R D n.log2 / n

theorem factor_nonneg (order : Order) (epoch : Nat) : 0 ≤ (factor order epoch : ℝ) := by
  positivity

theorem threshold_positive (order : Order) (R : ℚ) (hR : 0 < R) (D epoch : Nat) :
    0 < threshold order R D epoch := by
  unfold threshold
  positivity

theorem threshold_square (order : Order) (R : ℚ) (D epoch : Nat) :
    (factor order epoch : ℝ) * horizon epoch * D * (R : ℝ)^2 ≤
      (threshold order R D epoch : ℝ)^2 := by
  let M := factor order epoch * horizon epoch * D
  have hMs : (M : ℝ) ≤ (Nat.sqrt M + 1 : Nat)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' M).le
  have h := mul_le_mul_of_nonneg_left hMs (sq_nonneg (R : ℝ))
  simpa only [threshold, M, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h

theorem epoch_horizon (n : Nat) : n ≤ horizon n.log2 := by
  rw [horizon, Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

theorem epoch_bounded {n J : Nat} (hn : 0 < n) (hnJ : n < 2^J) : n.log2 < J := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_lt_of_lt_pow hn.ne' hnJ

private theorem ratio_le (order : Order) (R : ℚ) (hR : 0 < R) (D : Nat) (hD : 0 < D)
    (epoch : Nat) (V : ℝ) (hV : V ≤ (R : ℝ)^2) :
    (factor order epoch : ℝ) * horizon epoch * V /
      (threshold order R D epoch : ℝ)^2 ≤ 1/(D : ℝ) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have ht : (0 : ℝ) < threshold order R D epoch :=
    Rat.cast_pos.mpr (threshold_positive order R hR D epoch)
  apply (div_le_div_iff₀ (sq_pos_of_pos ht) hDR).mpr
  have hm := mul_le_mul_of_nonneg_left hV
    (show 0 ≤ (factor order epoch : ℝ) * horizon epoch * D by positivity)
  have hs := threshold_square order R D epoch
  nlinarith

variable {p : Nat} [Fact p.Prime]

theorem pairwise_epoch_bound (data : Fin p → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (D : Nat) (hD : 0 < D) (epoch : Nat) :
    PairwiseGenerator.seedLaw.real {seed | ∃ n : Nat, n ≤ horizon epoch ∧
      (threshold .pairwise R D epoch : ℝ) ≤ |RademacherMenshov.blockSum
        (fun i => PairwiseGenerator.centeredObservation data i seed) 0 n|} ≤ 1/(D : ℝ) := by
  have ht : (0 : ℝ) < threshold .pairwise R D epoch :=
    Rat.cast_pos.mpr (threshold_positive _ _ hR _ _)
  apply (PairwiseGenerator.maximal_tail data (epoch+1) _ ht).trans
  have h := ratio_le .pairwise R hR D hD epoch (populationVariance data)
    (Statistics.populationVariance_le_sq (Nat.Prime.pos Fact.out) data R hdata)
  simpa only [factor, horizon, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, add_assoc, one_add_one_eq_two] using h

theorem fourwise_epoch_bound (hp : 4 ≤ p) (data : Fin p → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (D : Nat) (hD : 0 < D) (epoch : Nat) :
    (PolynomialGenerator.seedLaw 4).real {seed | ∃ n : Nat, n ≤ horizon epoch ∧
      (threshold .fourWise R D epoch : ℝ) ≤ |RademacherMenshov.blockSum
        (fun i => PolynomialGenerator.centeredObservation (k := 4) data i seed) 0 n|} ≤
      1/(D : ℝ) := by
  have ht : (0 : ℝ) < threshold .fourWise R D epoch :=
    Rat.cast_pos.mpr (threshold_positive _ _ hR _ _)
  apply (PolynomialGenerator.maximal_tail hp data (horizon epoch) _ ht).trans
  apply (le_trans (b := 66*(horizon epoch : ℝ)*populationVariance data /
      (threshold .fourWise R D epoch : ℝ)^2) ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hmin : (min (horizon epoch) p : Nat) ≤ horizon epoch := min_le_left _ _
    have hv := populationVariance_nonneg (Nat.Prime.pos Fact.out) data
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmin) (by norm_num : (0 : ℝ) ≤ 66)) hv
  · exact ratio_le .fourWise R hR D hD epoch (populationVariance data)
      (Statistics.populationVariance_le_sq (Nat.Prime.pos Fact.out) data R hdata)

/-- Union of maximal events, rather than a union over individual times.
There is no independence or martingale premise between epochs. -/
theorem simultaneous_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (J D : Nat) (events : Fin J → Set Ω)
    (hevents : ∀ e, P.real (events e) ≤ 1/(D : ℝ)) :
    P.real (⋃ e, events e) ≤ (J : ℝ)/(D : ℝ) := by
  apply (measureReal_iUnion_fintype_le events).trans
  have h := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hevents e)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_eq_mul_inv, one_mul] using h

theorem pairwise_stitched_bound (data : Fin p → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (J D : Nat) (hD : 0 < D) :
    PairwiseGenerator.seedLaw.real {seed | ∃ n : Nat, 0 < n ∧ n < 2^J ∧
      (threshold .pairwise R D n.log2 : ℝ) ≤ |RademacherMenshov.blockSum
        (fun i => PairwiseGenerator.centeredObservation data i seed) 0 n|} ≤ (J : ℝ)/D := by
  let events (e : Fin J) := {seed | ∃ n : Nat, n ≤ horizon e.val ∧
    (threshold .pairwise R D e.val : ℝ) ≤ |RademacherMenshov.blockSum
      (fun i => PairwiseGenerator.centeredObservation data i seed) 0 n|}
  apply (measureReal_mono (μ := PairwiseGenerator.seedLaw) (show _ ⊆ ⋃ e, events e from ?_)).trans
    (simultaneous_bound _ J D events (fun e => pairwise_epoch_bound data R hR hdata D hD e.val))
  rintro seed ⟨n, hn, hnJ, hbad⟩
  exact Set.mem_iUnion.mpr ⟨⟨n.log2, epoch_bounded hn hnJ⟩, n, epoch_horizon n, hbad⟩

theorem fourwise_stitched_bound (hp : 4 ≤ p) (data : Fin p → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (J D : Nat) (hD : 0 < D) :
    (PolynomialGenerator.seedLaw 4).real {seed | ∃ n : Nat, 0 < n ∧ n < 2^J ∧
      (threshold .fourWise R D n.log2 : ℝ) ≤ |RademacherMenshov.blockSum
        (fun i => PolynomialGenerator.centeredObservation (k := 4) data i seed) 0 n|} ≤ (J : ℝ)/D := by
  let events (e : Fin J) := {seed | ∃ n : Nat, n ≤ horizon e.val ∧
    (threshold .fourWise R D e.val : ℝ) ≤ |RademacherMenshov.blockSum
      (fun i => PolynomialGenerator.centeredObservation (k := 4) data i seed) 0 n|}
  apply (measureReal_mono (μ := PolynomialGenerator.seedLaw 4) (show _ ⊆ ⋃ e, events e from ?_)).trans
    (simultaneous_bound _ J D events (fun e => fourwise_epoch_bound hp data R hR hdata D hD e.val))
  rintro seed ⟨n, hn, hnJ, hbad⟩
  exact Set.mem_iUnion.mpr ⟨⟨n.log2, epoch_bounded hn hnJ⟩, n, epoch_horizon n, hbad⟩

end Stochastic.FiniteStitch
