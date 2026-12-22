-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.Walsh.Timeline
@[expose] public section

namespace Stochastic.WalshTimeline
open MeasureTheory ProbabilityTheory

def timedBit (n : Nat) (ω : Source) : Bool :=
  let site := timeline.symm n
  WalshLevel.outputBit (offset site.1) site.2 (ω site.1)

theorem timedBit_measurable (n : Nat) : Measurable (timedBit n) := by
  let site := timeline.symm n
  change Measurable (WalshLevel.outputBit (offset site.1) site.2 ∘ fun ω : Source => ω site.1)
  exact (Measurable.of_discrete : Measurable (WalshLevel.outputBit (offset site.1) site.2)).comp
    (measurable_pi_apply site.1)

theorem local_bit_law (k : Nat) (site : LevelSite k) :
    (levelProgram k).law.map (WalshLevel.outputBit (offset k) site) = Program.coin.law := by
  have functions : RademacherThree.output (WalshLevel.realValue (offset k)) site =
      WalshLevel.outputBit (offset k) site := by
    funext seed
    exact WalshLevel.output_eq (offset k) site seed
  rw [← functions]
  ext bit
  rw [levelProgram, RademacherThree.output_mass _ _ (WalshLevel.moments (offset k)),
    EntropyBits.coin_mass]

theorem bit_marginal (n : Nat) : measure.map (timedBit n) = Program.coin.law.toMeasure := by
  let site := timeline.symm n
  have bit_measurable : Measurable (WalshLevel.outputBit (offset site.1) site.2) :=
    Measurable.of_discrete
  change measure.map (WalshLevel.outputBit (offset site.1) site.2 ∘ fun ω : Source => ω site.1) = _
  rw [← Measure.map_map bit_measurable (measurable_pi_apply site.1)]
  change ((Measure.infinitePi (fun k => (levelProgram k).law.toMeasure)).map
    (fun ω => ω site.1)).map (WalshLevel.outputBit (offset site.1) site.2) = _
  rw [Measure.infinitePi_map_eval, PMF.toMeasure_map _ _ bit_measurable, local_bit_law]

theorem local_limited_bits (k : Nat) :
    LimitedIndependent 3 (WalshLevel.outputBit (offset k)) (levelProgram k).law.toMeasure := by
  have h := RademacherThree.limited_output _ _ (WalshLevel.moments (offset k))
  have functions : RademacherThree.output (WalshLevel.realValue (offset k)) =
      WalshLevel.outputBit (offset k) := by
    funext site seed
    exact WalshLevel.output_eq (offset k) site seed
  rw [functions] at h
  exact h

theorem bits_limited_independent : LimitedIndependent 3 timedBit measure := by
  have all := LimitedProduct.limited_sigma (fun k => (levelProgram k).law.toMeasure)
    (fun k => WalshLevel.outputBit (offset k)) (fun _ _ => Measurable.of_discrete)
    3 local_limited_bits
  intro t sites distinct budget
  exact all t (fun i => timeline.symm (sites i)) (timeline.symm.injective.comp distinct) budget

/-- Every tuple of at most three distinct natural times has exactly the
IID fair-bit law, under one fixed infinite ensemble. -/
theorem bits_tuple_law {t : Nat} (sites : Fin t → Nat) (distinct : Function.Injective sites)
    (budget : t ≤ 3) :
    measure.map (fun ω i => timedBit (sites i) ω) = (EntropyBits.bitProgram t).law.toMeasure := by
  rw [(bits_limited_independent t sites distinct budget).map_fun_eq_pi_map
    (fun i => (timedBit_measurable (sites i)).aemeasurable)]
  simp_rw [bit_marginal]
  exact (Program.law_iid_toMeasure t Program.coin).symm

theorem timedReal_measurable (n : Nat) : Measurable (timedReal n) := by
  let site := timeline.symm n
  change Measurable (WalshLevel.realValue (offset site.1) site.2 ∘ fun ω : Source => ω site.1)
  exact (Measurable.of_discrete : Measurable (WalshLevel.realValue (offset site.1) site.2)).comp
    (measurable_pi_apply site.1)

theorem timedReal_integrable (n : Nat) : Integrable (timedReal n) measure := by
  let site := timeline.symm n
  have mapped : Integrable (WalshLevel.realValue (offset site.1) site.2)
      (measure.map (fun ω => ω site.1)) := by
    change Integrable _ ((Measure.infinitePi (fun k => (levelProgram k).law.toMeasure)).map _)
    rw [Measure.infinitePi_map_eval]
    exact Program.integrable_law _ _
  exact (integrable_map_measure
    ((Measurable.of_discrete : Measurable (WalshLevel.realValue (offset site.1) site.2)).aestronglyMeasurable)
    (measurable_pi_apply site.1).aemeasurable).mp mapped

theorem mean_zero (n : Nat) : (∫ ω, timedReal n ω ∂measure) = 0 := by
  let site := timeline.symm n
  have pulled := integral_map_of_stronglyMeasurable (μ := measure)
    (measurable_pi_apply site.1)
    ((Measurable.of_discrete : Measurable (WalshLevel.realValue (offset site.1) site.2)).stronglyMeasurable)
  change (∫ seed, WalshLevel.realValue (offset site.1) site.2 seed
      ∂(Measure.infinitePi (fun k => (levelProgram k).law.toMeasure)).map (fun ω => ω site.1)) =
    (∫ ω, timedReal n ω ∂measure) at pulled
  rw [Measure.infinitePi_map_eval, ← Program.expect_eq_integral, levelProgram,
    (WalshLevel.moments (offset site.1)).mean] at pulled
  exact pulled.symm

theorem square_one (n : Nat) (ω : Source) : timedReal n ω ^ 2 = 1 := by
  have integer : timedValue n ω ^ 2 = 1 := by simpa only [pow_two] using unit n ω
  change (timedValue n ω : ℝ) ^ 2 = 1
  exact_mod_cast integer

end Stochastic.WalshTimeline
