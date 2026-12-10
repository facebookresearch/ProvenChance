-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Pipeline
@[expose] public section

namespace Stochastic.GaussianSmoothing
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

/-- Only a proved conservative CDF upper enclosure may authorize a radius. -/
def radiusGate (n : Nat) (epsilon threshold : ℚ) : Bool :=
  decide (0<threshold ∧ (GaussianEnclosure.fastBounds threshold).upper≤1-epsilon-error n)

def radius (sigma : PositiveParameter) (threshold : ℚ) : ℚ := sigma.value*threshold

theorem radius_gate_cdf (n : Nat) (epsilon threshold : ℚ) (gate : radiusGate n epsilon threshold=true) :
    GaussianCDF.cdf (threshold : ℝ)≤1-(epsilon : ℝ)-(error n : ℝ) := by
  have upper := (of_decide_eq_true gate).2
  have sound := (GaussianEnclosure.fastBounds_sound threshold).2
  exact sound.trans (by exact_mod_cast upper)

theorem cdf_zero : GaussianCDF.cdf 0=1/2 := by
  rw [GaussianCDF.cdf_integral,intervalIntegral.integral_same,add_zero]

/-- If the actual native failure probability is below its certified endpoint,
every real perturbation strictly inside the returned radius preserves a
strict majority of the target class under centered rounded smoothing. -/
theorem valid_radius {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) (epsilon threshold : ℚ)
    (gate : radiusGate n epsilon threshold=true)
    (native_bound : BinomialTrials.probability
      (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label))≤(epsilon : ℝ))
    (shift : Fin n → ℝ) (inside : GaussianProjection.length shift<(radius sigma threshold : ℝ)) :
    1/2<(law (fun i => (center i : ℝ)+shift i) (sigma.value : ℝ) classifier).real {label} := by
  have positive : 0<(sigma.value : ℝ) := by exact_mod_cast sigma.positive
  have mass := (radius_gate_cdf n epsilon threshold gate).trans
    (native_to_ideal_mass center sigma classifier label (epsilon : ℝ) native_bound)
  have lower := lower_mass (fun i => (center i : ℝ)) shift (sigma.value : ℝ) positive classifier label (threshold : ℝ) mass
  have division : GaussianProjection.length shift/(sigma.value : ℝ)<(threshold : ℝ) := by
    rw [div_lt_iff₀ positive]
    simpa only [radius,Rat.cast_mul,mul_comm] using inside
  have strict := GaussianCDF.cdf_strictMono (show 0<(threshold : ℝ)-GaussianProjection.length shift/(sigma.value : ℝ) by linarith)
  rw [cdf_zero] at strict
  exact strict.trans_le lower

def certifies {n classes : Nat} (trials : Nat) (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (words : EntropyVector.Words (trials*(n*4))) : Bool :=
  radiusGate n epsilon threshold &&
    SeededTrials.accepts trials (n*4) (failure center sigma classifier label) level epsilon fuel words

/-- Incorrect-radius certificates include every real perturbation, not a
finite attack set. Their probability is derived from the actual native
trial codec/count and exact Clopper–Pearson coverage. -/
theorem false_radius (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (level_positive : 0<level) (level_lt_one : level<1) :
    (EntropyVector.seedProgram (trials*(n*4))).law.toOuterMeasure {words |
      certifies trials center sigma classifier label level epsilon threshold fuel words=true ∧
        ∃ shift : Fin n → ℝ, GaussianProjection.length shift<(radius sigma threshold : ℝ) ∧
          (law (fun i => (center i : ℝ)+shift i) (sigma.value : ℝ) classifier).real {label}≤1/2} ≤
      ENNReal.ofReal (level : ℝ) := by
  have subset : {words : EntropyVector.Words (trials*(n*4)) |
      certifies trials center sigma classifier label level epsilon threshold fuel words=true ∧
        ∃ shift : Fin n → ℝ, GaussianProjection.length shift<(radius sigma threshold : ℝ) ∧
          (law (fun i => (center i : ℝ)+shift i) (sigma.value : ℝ) classifier).real {label}≤1/2} ⊆
      {words | SeededTrials.accepts trials (n*4) (failure center sigma classifier label) level epsilon fuel words=true ∧
        (epsilon : ℝ)<BinomialTrials.probability (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label))} := by
    intro words bad
    have accepted := Bool.and_eq_true_iff.mp bad.1
    refine ⟨accepted.2,?_⟩
    by_contra probability_bound
    have native_bound := le_of_not_gt probability_bound
    obtain ⟨shift,inside,failed_majority⟩ := bad.2
    have majority := valid_radius center sigma classifier label epsilon threshold accepted.1 native_bound shift inside
    exact (not_lt_of_ge failed_majority) majority
  exact (OuterMeasure.mono _ subset).trans
    (SeededTrials.false_certification trials (n*4) (failure center sigma classifier label)
      level epsilon fuel level_positive level_lt_one)

/-- A nonideal complete joint source law transfers through the same actual
radius test. Marginally uniform words do not imply independent trials. -/
theorem source_false_radius (trials : Nat) {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (level epsilon threshold : ℚ) (fuel : Nat) (level_positive : 0<level) (level_lt_one : level<1)
    (source : PMF (EntropyVector.Words (trials*(n*4)))) (scale slack : ENNReal)
    (source_law : LawApproximation source (EntropyVector.seedProgram (trials*(n*4))).law scale slack) :
    source.toOuterMeasure {words |
      certifies trials center sigma classifier label level epsilon threshold fuel words=true ∧
        ∃ shift : Fin n → ℝ, GaussianProjection.length shift<(radius sigma threshold : ℝ) ∧
          (law (fun i => (center i : ℝ)+shift i) (sigma.value : ℝ) classifier).real {label}≤1/2} ≤
      min 1 (scale*ENNReal.ofReal (level : ℝ)+slack) :=
  source_law.transfer _ (false_radius trials center sigma classifier label level epsilon threshold fuel level_positive level_lt_one)

end Stochastic.GaussianSmoothing
