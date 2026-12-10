-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.PolynomialFourthRange
public import Stochastic.Statistics.FiniteStitch

@[expose] public section

/-! Executable fourth-root confidence boundaries for one degree-three seeded
stream. Every epoch is bounded by a fourth maximal moment, and the union is
over epochs rather than individual times. No martingale premise is used.
-/

namespace Stochastic.FourthStitch

open MeasureTheory
open scoped ENNReal

def ceilRoot (n : Nat) : Nat := Nat.sqrt (Nat.sqrt n)+1

theorem ceilRoot_positive (n : Nat) : 0 < ceilRoot n := Nat.succ_pos _

theorem ceilRoot_power (n : Nat) : n < (ceilRoot n)^4 := by
  have houter := Nat.lt_succ_sqrt' n
  have hinner : Nat.sqrt n+1 ≤ (Nat.sqrt (Nat.sqrt n)+1)^2 := Nat.lt_succ_sqrt' (Nat.sqrt n)
  have hpow := Nat.pow_le_pow_left hinner 2
  simpa only [ceilRoot,← pow_mul,show (2 : Nat)*2 = 4 by decide] using houter.trans_le hpow

def threshold (R : ℚ) (D epoch : Nat) : ℚ :=
  R*ceilRoot (8224*(FiniteStitch.horizon epoch)^2*D)

def radius (R : ℚ) (D n : Nat) : ℚ := threshold R D n.log2/n

theorem threshold_positive (R : ℚ) (hR : 0 < R) (D epoch : Nat) : 0 < threshold R D epoch := by
  unfold threshold
  exact mul_pos hR (Nat.cast_pos.mpr (ceilRoot_positive _))

theorem threshold_fourth (R : ℚ) (D epoch : Nat) :
    (8224 : ℝ)*(FiniteStitch.horizon epoch : ℝ)^2*D*(R : ℝ)^4 ≤
      (threshold R D epoch : ℝ)^4 := by
  let m := 8224*(FiniteStitch.horizon epoch)^2*D
  have hm : (m : ℝ) ≤ (ceilRoot m : ℝ)^4 := by exact_mod_cast (ceilRoot_power m).le
  have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (R : ℝ)^4)
  simpa only [threshold,m,Rat.cast_mul,Rat.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,mul_comm,mul_left_comm,mul_assoc] using h

variable {p : Nat} [Fact p.Prime]

theorem epoch_bound (hp : 4 ≤ p) (data : Fin p → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (D : Nat) (hD : 0 < D) (epoch : Nat) :
    (PolynomialGenerator.seedLaw 4).real {seed | ∃ n : Nat, n ≤ FiniteStitch.horizon epoch ∧
      (threshold R D epoch : ℝ) ≤ |RademacherMenshov.blockSum
        (fun i => PolynomialGenerator.centeredObservation (k := 4) data i seed) 0 n|} ≤ 1/(D : ℝ) := by
  have ht : (0 : ℝ) < threshold R D epoch := Rat.cast_pos.mpr (threshold_positive R hR D epoch)
  apply (PolynomialGenerator.maximal_fourth_range hp data R hdata
    (FiniteStitch.horizon epoch) (Nat.two_pow_pos _) _ ht).trans
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  apply (div_le_div_iff₀ (pow_pos ht 4) hDR).mpr
  simpa only [one_mul,mul_comm,mul_left_comm,mul_assoc] using threshold_fourth R D epoch

/-- One all-prefix event for the same finite coefficient seed at every time.
Any data-dependent stop within the horizon is covered by this event. -/
theorem stitched_bound (hp : 4 ≤ p) (data : Fin p → ℝ) (R : ℚ) (hR : 0 < R)
    (hdata : ∀ i, |data i| ≤ (R : ℝ)) (J D : Nat) (hD : 0 < D) :
    (PolynomialGenerator.seedLaw 4).real {seed | ∃ n : Nat, 0 < n ∧ n < 2^J ∧
      (threshold R D n.log2 : ℝ) ≤ |RademacherMenshov.blockSum
        (fun i => PolynomialGenerator.centeredObservation (k := 4) data i seed) 0 n|} ≤ (J : ℝ)/D := by
  let events (e : Fin J) := {seed | ∃ n : Nat, n ≤ FiniteStitch.horizon e.val ∧
    (threshold R D e.val : ℝ) ≤ |RademacherMenshov.blockSum
      (fun i => PolynomialGenerator.centeredObservation (k := 4) data i seed) 0 n|}
  apply (measureReal_mono (μ := PolynomialGenerator.seedLaw 4) (show _ ⊆ ⋃ e, events e from ?_)).trans
    (FiniteStitch.simultaneous_bound _ J D events (fun e => epoch_bound hp data R hR hdata D hD e.val))
  rintro seed ⟨n,hn,hnJ,hbad⟩
  exact Set.mem_iUnion.mpr ⟨⟨n.log2,FiniteStitch.epoch_bounded hn hnJ⟩,n,FiniteStitch.epoch_horizon n,hbad⟩

end Stochastic.FourthStitch
