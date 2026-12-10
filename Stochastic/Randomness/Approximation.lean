-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness

@[expose] public section

namespace Stochastic

open MeasureTheory
open scoped ENNReal

/-- A scaled all-event contract for discrete source laws. Both errors and
likelihood inflation are explicit, and no joint IID source law is inferred. -/
structure LawApproximation {α : Type*} (actual ideal : PMF α)
    (scale slack : ENNReal) : Prop where
  event_bound : ∀ event : Set α,
    actual.toOuterMeasure event ≤ scale * ideal.toOuterMeasure event + slack

namespace LawApproximation

variable {α β : Type*}

theorem probability_le_one (source : PMF α) (event : Set α) :
    source.toOuterMeasure event ≤ 1 := by
  apply le_trans (OuterMeasure.mono _ (Set.subset_univ _))
  exact le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))

theorem exact (source : PMF α) : LawApproximation source source 1 0 :=
  ⟨fun _ => by simp⟩

theorem universal (actual ideal : PMF α) : LawApproximation actual ideal 0 1 :=
  ⟨fun event => by simpa using probability_le_one actual event⟩

theorem of_pointwise {actual ideal : PMF α} {scale : ENNReal}
    (h : ∀ value, actual value ≤ scale * ideal value) :
    LawApproximation actual ideal scale 0 := by
  constructor
  intro event
  rw [add_zero, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  calc
    ∑' value, event.indicator actual value ≤
        ∑' value, scale * event.indicator ideal value := by
      apply tsum_le_tsum
      intro value
      by_cases hv : value ∈ event
      · simpa only [Set.indicator_of_mem hv] using h value
      · simp only [Set.indicator_of_notMem hv, mul_zero, le_refl]
    _ = scale * ∑' value, event.indicator ideal value := ENNReal.tsum_mul_left

theorem map {actual ideal : PMF α} {scale slack : ENNReal}
    (h : LawApproximation actual ideal scale slack) (f : α → β) :
    LawApproximation (actual.map f) (ideal.map f) scale slack := by
  constructor
  intro event
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact h.event_bound (f ⁻¹' event)

theorem trans {p q r : PMF α} {scale slack nextScale nextSlack : ENNReal}
    (h : LawApproximation p q scale slack)
    (k : LawApproximation q r nextScale nextSlack) :
    LawApproximation p r (scale * nextScale) (slack + scale * nextSlack) := by
  constructor
  intro event
  calc
    p.toOuterMeasure event ≤ scale * q.toOuterMeasure event + slack := h.event_bound event
    _ ≤ scale * (nextScale * r.toOuterMeasure event + nextSlack) + slack := by
      gcongr
      exact k.event_bound event
    _ = (scale * nextScale) * r.toOuterMeasure event + (slack + scale * nextSlack) := by
      simp only [mul_add, mul_assoc]
      ac_rfl

theorem transfer {actual ideal : PMF α} {scale slack bound : ENNReal}
    (h : LawApproximation actual ideal scale slack) (event : Set α)
    (hb : ideal.toOuterMeasure event ≤ bound) :
    actual.toOuterMeasure event ≤ min 1 (scale * bound + slack) := by
  apply le_min (probability_le_one actual event)
  exact (h.event_bound event).trans (by gcongr)

/-- Conditional mass keeps the acceptance denominator explicit. Results below
require positive acceptance, rather than assigning a probability to an empty
selection. -/
noncomputable def conditionalMass (source : PMF α) (event accepted : Set α) : ENNReal :=
  source.toOuterMeasure (event ∩ accepted) / source.toOuterMeasure accepted

theorem conditional_transfer {actual ideal : PMF α} {scale slack bound : ENNReal}
    (h : LawApproximation actual ideal scale slack) (event accepted : Set α)
    (ha : 0 < actual.toOuterMeasure accepted)
    (hb : ideal.toOuterMeasure event ≤ bound) :
    conditionalMass actual event accepted ≤
      min 1 ((scale * bound + slack) / actual.toOuterMeasure accepted) := by
  have hfinite : actual.toOuterMeasure accepted ≠ ⊤ :=
    ne_of_lt ((probability_le_one actual accepted).trans_lt (by simp))
  have hsub : actual.toOuterMeasure (event ∩ accepted) ≤ actual.toOuterMeasure accepted :=
    OuterMeasure.mono _ Set.inter_subset_right
  have hone : conditionalMass actual event accepted ≤ 1 := by
    unfold conditionalMass
    calc
      _ ≤ actual.toOuterMeasure accepted / actual.toOuterMeasure accepted :=
        ENNReal.div_le_div_right hsub _
      _ = 1 := ENNReal.div_self (ne_of_gt ha) hfinite
  apply le_min hone
  apply ENNReal.div_le_div_right
  exact (h.event_bound (event ∩ accepted)).trans (by
    gcongr
    exact (OuterMeasure.mono _ Set.inter_subset_left).trans hb)

end LawApproximation

/-- Executable coefficients with a proof of their source-law interpretation.
The source PMFs are type indices; the runtime certificate carries rational
coefficients, not an enumeration of the source's whole sample space. -/
structure LawCertificate {α : Type*} (actual ideal : PMF α) where
  scale : ℚ
  slack : ℚ
  scale_nonneg : 0 ≤ scale
  slack_nonneg : 0 ≤ slack
  sound : LawApproximation actual ideal (ENNReal.ofReal (scale : ℝ)) (ENNReal.ofReal (slack : ℝ))

namespace LawCertificate

variable {α : Type*} {actual ideal : PMF α}

@[macro_inline] def bound (certificate : LawCertificate actual ideal) (modelBound : ℚ) : ℚ :=
  min 1 (certificate.scale * modelBound + certificate.slack)

/-- Compose executable coefficients while keeping PMF labels and all source
proofs in erased arguments. -/
@[macro_inline] def compose {p q r : PMF α}
    (first : LawCertificate p q) (second : LawCertificate q r) : LawCertificate p r where
  scale := first.scale * second.scale
  slack := first.slack + first.scale * second.slack
  scale_nonneg := mul_nonneg first.scale_nonneg second.scale_nonneg
  slack_nonneg := add_nonneg first.slack_nonneg (mul_nonneg first.scale_nonneg second.slack_nonneg)
  sound := by
    have hg : 0 ≤ (first.scale : ℝ) := by exact_mod_cast first.scale_nonneg
    have hd : 0 ≤ (first.slack : ℝ) := by exact_mod_cast first.slack_nonneg
    have he : 0 ≤ (second.slack : ℝ) := by exact_mod_cast second.slack_nonneg
    simpa only [Rat.cast_mul, Rat.cast_add, ENNReal.ofReal_mul hg,
      ENNReal.ofReal_add hd (mul_nonneg hg he)] using first.sound.trans second.sound

theorem bound_nonneg (certificate : LawCertificate actual ideal) (modelBound : ℚ)
    (hb : 0 ≤ modelBound) : 0 ≤ certificate.bound modelBound := by
  apply le_min (by norm_num)
  exact add_nonneg (mul_nonneg certificate.scale_nonneg hb) certificate.slack_nonneg

theorem transfer (certificate : LawCertificate actual ideal) (event : Set α)
    (modelBound : ℚ) (hb : 0 ≤ modelBound)
    (hmodel : ideal.toOuterMeasure event ≤ ENNReal.ofReal (modelBound : ℝ)) :
    actual.toOuterMeasure event ≤ ENNReal.ofReal (certificate.bound modelBound : ℝ) := by
  have hs : 0 ≤ (certificate.scale : ℝ) := by exact_mod_cast certificate.scale_nonneg
  have hd : 0 ≤ (certificate.slack : ℝ) := by exact_mod_cast certificate.slack_nonneg
  have hB : 0 ≤ (modelBound : ℝ) := by exact_mod_cast hb
  simpa only [bound, Rat.cast_min, Rat.cast_one, Rat.cast_add, Rat.cast_mul,
    ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_add (mul_nonneg hs hB) hd,
    ENNReal.ofReal_mul hs] using certificate.sound.transfer event hmodel

end LawCertificate
end Stochastic
