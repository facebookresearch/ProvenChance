-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Law
public import Stochastic.Randomness.LawApproxReal
@[expose] public section

namespace Stochastic.GaussianSmoothing
open MeasureTheory ProbabilityTheory Set ContinuousSampling
open scoped BigOperators NNReal ENNReal

def parameters {n : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter) : Fin n → LocationScaleQuantile.Parameters :=
  fun i => ⟨center i,sigma⟩

@[fun_prop] theorem measurable_affine {n : Nat} (center : Fin n → ℝ) (sigma : ℝ) :
    Measurable (affine center sigma) := by
  unfold affine
  fun_prop

/-- The actual parameterized sampler's continuous measure is the centered
Gaussian affine map used in the smoothing theorem. -/
theorem vector_measure {n : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter) :
    GaussianVector.measure (parameters center sigma)=
      (GaussianShift.productBase n).map (affine (fun i => (center i : ℝ)) (sigma.value : ℝ)) := by
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin n => gaussianReal 0 (1 : ℝ≥0))
    (f := fun i => LocationScaleCDF.affine (center i : ℝ) (sigma.value : ℝ))
    (fun i => (LocationScaleCDF.affine_measurable (center i : ℝ) (sigma.value : ℝ)).aemeasurable)
  exact h.symm

noncomputable def idealClassLaw {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) : PMF (Fin classes) :=
  (Algorithm.idealLaw (GaussianVector.algorithm n (parameters center sigma))).map classifier

noncomputable def nativeClassLaw {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) : PMF (Fin classes) :=
  (Algorithm.compile (GaussianVector.algorithm n (parameters center sigma))).law.map classifier

theorem ideal_class_measure {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) :
    (idealClassLaw center sigma classifier).toMeasure=law (fun i => (center i : ℝ)) (sigma.value : ℝ) classifier := by
  unfold idealClassLaw
  rw [← PMF.toMeasure_map _ _ (Measurable.of_discrete),GaussianVector.ideal_toMeasure,vector_measure,
    Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

def error (n : Nat) : ℚ := (n : ℚ)/2^128

theorem error_nonnegative (n : Nat) : 0 ≤ error n := by unfold error; positivity

theorem error_ennreal (n : Nat) : ENNReal.ofReal (error n : ℝ)=(n : ENNReal)*ENNReal.ofReal (1/2^128) := by
  simp only [error,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  rw [show (n : ℝ)/2^128=(n : ℝ)*(1/2^128) from by ring]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast]

theorem class_approximation {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) :
    LawApproximation (idealClassLaw center sigma classifier) (nativeClassLaw center sigma classifier)
      1 (ENNReal.ofReal (error n : ℝ)) := by
  have h := (GaussianVector.approximation n (parameters center sigma)).2.map classifier
  rw [← error_ennreal] at h
  exact h

def failure {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes)
    (words : EntropyVector.Words (n*4)) : Bool :=
  decide (classifier (GaussianVector.runWords n (parameters center sigma) words)≠label)

theorem failure_law {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) :
    (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label)).law=
      (nativeClassLaw center sigma classifier).map (fun result => decide (result≠label)) := by
  have h := congrArg (fun p : PMF (Fin n → Float) => p.map (fun values => decide (classifier values≠label)))
    (GaussianVector.runWords_law n (parameters center sigma))
  rw [PMF.map_comp] at h
  have function : (fun values => decide (classifier values≠label)) ∘
      GaussianVector.runWords n (parameters center sigma)=failure center sigma classifier label := rfl
  rw [function] at h
  rw [SeededTrials.referenceTrial,Program.law_map,nativeClassLaw,PMF.map_comp]
  exact h

/-- The scalar failure probability in the actual native Clopper–Pearson
trial is the complement of the target class in the same sampler law. -/
theorem failure_probability {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) :
    BinomialTrials.probability (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label))=
      (nativeClassLaw center sigma classifier).toMeasure.real ({label}ᶜ) := by
  unfold BinomialTrials.probability
  rw [failure_law]
  have h := congrArg ENNReal.toReal
    (((nativeClassLaw center sigma classifier).map (fun result => decide (result≠label))).toMeasure_apply_singleton
      true (measurableSet_singleton true))
  rw [PMF.toMeasure_map_apply _ _ _ (Measurable.of_discrete) (measurableSet_singleton true)] at h
  have preimage : (fun result : Fin classes => decide (result≠label)) ⁻¹' {true}={label}ᶜ := by
    ext result
    simp
  rw [preimage] at h
  exact h.symm

/-- An upper bound on the actual native failure probability gives a lower
bound on the ideal rounded smoothing mass, charging sampler error once. -/
theorem native_to_ideal_mass {n classes : Nat} (center : Fin n → ℚ) (sigma : PositiveParameter)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) (epsilon : ℝ)
    (native_bound : BinomialTrials.probability
      (SeededTrials.referenceTrial (n*4) (failure center sigma classifier label)) ≤ epsilon) :
    1-epsilon-(error n : ℝ) ≤ (law (fun i => (center i : ℝ)) (sigma.value : ℝ) classifier).real {label} := by
  have bound := LawApproximation.real_event_bound (error n : ℝ)
    (by exact_mod_cast error_nonnegative n) (class_approximation center sigma classifier)
    ({label}ᶜ) (measurableSet_singleton label).compl
  rw [ideal_class_measure,measureReal_compl (measurableSet_singleton label),probReal_univ] at bound
  rw [failure_probability] at native_bound
  linarith

end Stochastic.GaussianSmoothing
