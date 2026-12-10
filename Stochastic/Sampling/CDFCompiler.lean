-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.FullIEEE.Distance
public import Stochastic.Sampling.FullIEEE.Enclosure
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.MonotoneCDFCompiler
open MeasureTheory ProbabilityTheory PartialCDFSearch Set
open scoped ENNReal

/-- A continuous source described by a monotone probability integral transform.
Flat CDF regions are permitted; no inverse or strict monotonicity is required. -/
structure Law where
  source : Probability ℝ
  cdf : ℝ → ℝ
  measurable : Measurable cdf
  monotone : Monotone cdf
  uniform_law : source.measure.map cdf = Probability.uniformUnit.measure

theorem Law.ae_no_boundary_image (law : Law) :
    ∀ᵐ x ∂law.source.measure, law.cdf x ∉ range (fun q : ℚ => law.cdf (q : ℝ)) := by
  let _ : NullSingletonClass Probability.uniformUnit.measure := by
    change NullSingletonClass (volume.restrict (Ico (0 : ℝ) 1))
    infer_instance
  have h := (countable_range (fun q : ℚ => law.cdf (q : ℝ))).ae_notMem
    Probability.uniformUnit.measure
  rw [← law.uniform_law] at h
  rw [ae_map_iff law.measurable.aemeasurable
    ((countable_range (fun q : ℚ => law.cdf (q : ℝ))).measurableSet.compl)] at h
  exact h

/-- Executable CDF bounds with the existing work/error budget, and soundness at
every internal IEEE cell boundary. The compiler supplies rounding refinement. -/
structure Certificate (config : FullIEEESampler.Config) (law : Law) : Prop where
  boundary_sound : ∀ j, 0 < j → j < FullIEEESampler.cells →
    ((config.bounds j).lower : ℝ) ≤ law.cdf (Numeric.IEEEFullGrid.boundary j) ∧
      law.cdf (Numeric.IEEEFullGrid.boundary j) ≤ ((config.bounds j).upper : ℝ)

theorem accepted_rounds (cfg : FullIEEESampler.Config) (law : Law)
    (certificate : Certificate cfg law) (x : ℝ)
    (hx : law.cdf x ∉ range (fun q : ℚ => law.cdf (q : ℝ)))
    (ticket : Fin (2^256)) (hcell : law.cdf x ∈ UnitUniform.cell ticket)
    (i : Fin FullIEEESampler.cells)
    (hi : FullIEEESampler.ticketOutput cfg ticket = some i) :
    Numeric.IEEEFullGrid.native i = IEEEUniform.ieeeRounded .nearest x := by
  have hb := FullIEEESampler.ticketOutput_enclosure cfg ticket i hi
  have hbl := Rat.cast_le (K := ℝ).mpr hb.1
  have hbu := Rat.cast_le (K := ℝ).mpr hb.2
  push_cast at hbl hbu
  simp only [UnitUniform.cell,mem_Ico,Nat.cast_pow,Nat.cast_ofNat] at hcell
  apply Numeric.IEEEFullGrid.rounds i x
  · intro hp
    have hs := (certificate.boundary_sound i.val hp i.isLt).2
    have he : law.cdf (Numeric.IEEEFullGrid.boundary i.val) ≠ law.cdf x :=
      fun h => hx ⟨Numeric.IEEEFullGrid.boundary i.val,h⟩
    have hstrict := lt_of_le_of_ne ((hs.trans hbl).trans hcell.1) he
    apply lt_of_not_ge
    intro h
    exact not_le_of_gt hstrict (law.monotone h)
  · intro hp
    have hs := (certificate.boundary_sound (i.val+1) (by omega) hp).1
    have hstrict := hcell.2.trans_le (hbu.trans hs)
    apply lt_of_not_ge
    intro h
    exact not_le_of_gt hstrict (law.monotone h)

noncomputable def model (cfg : FullIEEESampler.Config) (law : Law)
    (certificate : Certificate cfg law) : FullIEEESampler.Model cfg where
  source := law.source
  cdf := law.cdf
  cdf_measurable := law.measurable
  uniform_law := law.uniform_law
  accepted_rounds := by
    filter_upwards [law.ae_no_boundary_image] with x hx
    intro ticket hcell i hi
    exact accepted_rounds cfg law certificate x hx ticket hcell i hi

def native (cfg : FullIEEESampler.Config) : EntropyVector.Words 4 → Float :=
  FullIEEESampler.totalOutput cfg

def program (cfg : FullIEEESampler.Config) : Program Float := FullIEEESampler.totalProgram cfg

theorem native_no_nan (cfg : FullIEEESampler.Config) (words : EntropyVector.Words 4) :
    (native cfg words).isNaN = false := FullIEEESampler.totalOutput_no_nan cfg words

theorem event_upper (cfg : FullIEEESampler.Config) (law : Law)
    (certificate : Certificate cfg law) (s : Set Float) :
    (program cfg).law.toMeasure s ≤
      (law.source.measure.map (IEEEUniform.ieeeRounded .nearest)) s+
        ENNReal.ofReal (1/2^128) := FullIEEESampler.total_event_upper cfg (model cfg law certificate) s

theorem event_lower (cfg : FullIEEESampler.Config) (law : Law)
    (certificate : Certificate cfg law) (s : Set Float) :
    (law.source.measure.map (IEEEUniform.ieeeRounded .nearest)) s ≤
      (program cfg).law.toMeasure s+ENNReal.ofReal (1/2^128) :=
  FullIEEESampler.total_event_lower cfg (model cfg law certificate) s

noncomputable def distanceCertificate (cfg : FullIEEESampler.Config) (law : Law)
    (certificate : Certificate cfg law) :
    LawCertificate (program cfg).law (FullIEEESampler.roundedLaw cfg (model cfg law certificate)) :=
  FullIEEESampler.distanceCertificate cfg (model cfg law certificate)

theorem source_law_approximation (cfg : FullIEEESampler.Config) (law : Law)
    (certificate : Certificate cfg law) (source : PMF (EntropyVector.Words 4))
    (scale slack : ENNReal)
    (hSource : LawApproximation source (EntropyVector.seedProgram 4).law scale slack) :
    LawApproximation (source.map (native cfg))
      (FullIEEESampler.roundedLaw cfg (model cfg law certificate)) scale
      (slack+scale*ENNReal.ofReal (1/2^128)) :=
  FullIEEESampler.source_law_approximation cfg (model cfg law certificate) source scale slack hSource

end Stochastic.MonotoneCDFCompiler
