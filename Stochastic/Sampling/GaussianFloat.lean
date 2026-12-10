-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Constant
public import Stochastic.Numeric

@[expose] public section

namespace Stochastic.GaussianFloat

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Conversion uses the actual binary64 integer conversions and division.
The returned certificate checks its finite IEEE decoding. -/
def rationalToFloat (q : ℚ) : Float :=
  Float.ofModel (Float.Model.ofInt q.num) / Float.ofModel (Float.Model.ofNat q.den)

def affineNumber (mean scale : Input.Number) (q : ℚ) : Input.Number :=
  ⟨mean.rational+scale.rational*q, mean.floating+scale.floating*rationalToFloat q⟩

def certify (mean scale : Input.Number) (q : Option ℚ) : Option Numeric.Certificate :=
  q.bind (fun value => Numeric.certify (affineNumber mean scale value))

theorem certify_reference (mean scale : Input.Number) (input : Option ℚ)
    (c : Numeric.Certificate) (h : certify mean scale input = some c) :
    ∃ q, input = some q ∧ c.reference = mean.rational+scale.rational*q := by
  cases input with
  | none => contradiction
  | some q => exact ⟨q, rfl, Numeric.certify_reference _ c h⟩

def decoded : Option Numeric.Certificate → ℚ
  | none => 0
  | some c => c.represented

def arithmeticRadius : Option Numeric.Certificate → ℚ
  | none => 0
  | some c => c.radius

noncomputable def relation (mean scale radius : ℚ) (x : ℝ) (value : Option Numeric.Certificate) : Prop :=
  value = none ∨ |(decoded value : ℝ)-((mean : ℝ)+(scale : ℝ)*x)| ≤
    |(scale : ℝ)| * (radius : ℝ)+(arithmeticRadius value : ℝ)

theorem measurable_relation (mean scale radius : ℚ) :
    MeasurableSet {xy : ℝ × Option Numeric.Certificate | relation mean scale radius xy.1 xy.2} := by
  unfold relation
  have h1 : MeasurableSet {xy : ℝ × Option Numeric.Certificate | xy.2 = none} :=
    (MeasurableSet.singleton none).preimage measurable_snd
  have hd : Measurable (fun value : Option Numeric.Certificate => (decoded value : ℝ)) :=
    Measurable.of_discrete
  have hr : Measurable (fun value : Option Numeric.Certificate => (arithmeticRadius value : ℝ)) :=
    Measurable.of_discrete
  have h2 : MeasurableSet {xy : ℝ × Option Numeric.Certificate |
      |(decoded xy.2 : ℝ)-((mean : ℝ)+(scale : ℝ)*xy.1)| ≤
        |(scale : ℝ)| * (radius : ℝ)+(arithmeticRadius xy.2 : ℝ)} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact h1.union h2

theorem relation_of_error (mean scale : Input.Number) (radius : ℚ) (x : ℝ) (input : Option ℚ)
    (h : ∀ q : ℚ, input = some q → |(q : ℝ)-x| ≤ (radius : ℝ)) :
    relation mean.rational scale.rational radius x (certify mean scale input) := by
  cases hc : certify mean scale input with
  | none => exact Or.inl rfl
  | some c =>
    obtain ⟨q, hq, href⟩ := certify_reference mean scale input c hc
    have he := c.error_exact
    rw [href] at he
    push_cast at he
    have hs := mul_le_mul_of_nonneg_left (h q hq) (abs_nonneg (scale.rational : ℝ))
    have hid : ((mean.rational : ℝ)+(scale.rational : ℝ)*(q : ℝ))-
        ((mean.rational : ℝ)+(scale.rational : ℝ)*x) = (scale.rational : ℝ)*((q : ℝ)-x) := by ring
    unfold relation decoded arithmeticRadius
    apply Or.inr
    have ht := abs_sub_le (c.represented : ℝ)
      ((mean.rational : ℝ)+(scale.rational : ℝ)*(q : ℝ))
      ((mean.rational : ℝ)+(scale.rational : ℝ)*x)
    rw [hid, abs_mul] at ht
    linarith

theorem zero_relation (mean : Input.Number) (radius : ℚ) (x : ℝ) :
    relation mean.rational 0 radius x (Numeric.certify mean) := by
  cases hc : Numeric.certify mean with
  | none => exact Or.inl rfl
  | some c =>
    have href := Numeric.certify_reference mean c hc
    have he := c.error_exact.le
    rw [href] at he
    exact Or.inr (by simpa only [decoded, arithmeticRadius, Rat.cast_zero, abs_zero,
      zero_mul, add_zero, zero_add] using he)

/-- Affine binary64 execution can reuse any certified standard-normal source,
including sparse tables with a full 64-bit uniform index. -/
@[macro_inline] def fromSampler (mean scale : Input.Number) (radius : ℚ)
    (source : Sampler (Probability.normal 0 1)
      (fun x q => ∀ value : ℚ, q = some value → |(value : ℝ)-x| ≤ (radius : ℝ))) :
    Sampler (Probability.normal 0 1) (relation mean.rational scale.rational radius) :=
  if hs : scale.rational = 0 then
    Sampler.constant (relation mean.rational scale.rational radius) (Numeric.certify mean)
      (measurable_relation _ _ _)
      (Filter.Eventually.of_forall (fun x => by rw [hs]; exact zero_relation mean radius x))
  else
    source.map_native (certify mean scale) Measurable.of_discrete
      (relation mean.rational scale.rational radius) (measurable_relation _ _ _)
      (relation_of_error mean scale radius)

/-- Mean and scale may be any finite input numbers; zero scale gives a Dirac
law. Numerical conversion, arithmetic error, and overflow remain observable. -/
def sampler (mean scale : Input.Number) (n : Nat) (hn : 0 < n)
    (points : Array GaussianBounds.Point) (radius : ℚ) :
    Sampler (Probability.normal 0 1)
      (relation mean.rational scale.rational radius) :=
  if hs : scale.rational = 0 then
    Sampler.constant (relation mean.rational scale.rational radius) (Numeric.certify mean)
      (measurable_relation _ _ _)
      (Filter.Eventually.of_forall (fun x => by rw [hs]; exact zero_relation mean radius x))
  else
    (Sampler.normal n hn points radius).map_native (certify mean scale) Measurable.of_discrete
      (relation mean.rational scale.rational radius) (measurable_relation _ _ _)
      (relation_of_error mean scale radius)

/-- The ideal affine law is exactly Gaussian with variance `scale²`. -/
theorem affine_law (mean scale : ℝ) :
    (gaussianReal 0 (1 : ℝ≥0)).map (fun x => mean+scale*x) =
      gaussianReal mean ⟨scale^2, sq_nonneg scale⟩ := by
  rw [show (fun x => mean+scale*x) = (fun x => mean+x) ∘ (fun x => scale*x) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, mul_one, zero_add]
  rfl

theorem affine_probability (mean scale : ℝ) :
    (Probability.normal 0 1).map (fun x => mean+scale*x) (by fun_prop) =
      Probability.normal mean ⟨scale^2, sq_nonneg scale⟩ :=
  Probability.ext (affine_law mean scale)

/-- The public affine sampler has its actual Gaussian mean and variance in
the model type. Its native code retains the source and IEEE certificates. -/
@[macro_inline] def affineSampler (mean scale : Input.Number) (radius : ℚ)
    (source : Sampler (Probability.normal 0 1)
      (fun x q => ∀ value : ℚ, q = some value → |(value : ℝ)-x| ≤ (radius : ℝ))) :
    Sampler (Probability.normal (mean.rational : ℝ)
      ⟨(scale.rational : ℝ)^2, sq_nonneg _⟩)
      (relation 0 1 (|scale.rational| * radius)) :=
  ((fromSampler mean scale radius source).map (relation 0 1 (|scale.rational| * radius))
    (fun x => (mean.rational : ℝ)+(scale.rational : ℝ)*x) id (by fun_prop) measurable_id
    (measurable_relation _ _ _) (by
      intro x value h
      simpa only [relation, Rat.cast_zero, Rat.cast_one, zero_add, one_mul, abs_one,
        Rat.cast_mul, Rat.cast_abs, id_eq] using h)).transport
    (affine_probability mean.rational scale.rational)

theorem affine_program (mean scale : Input.Number) (radius : ℚ)
    (source : Sampler (Probability.normal 0 1)
      (fun x q => ∀ value : ℚ, q = some value → |(value : ℝ)-x| ≤ (radius : ℝ))) :
    (affineSampler mean scale radius source).program = (fromSampler mean scale radius source).program := by
  simp only [affineSampler, Sampler.transport, Sampler.map, Program.map_id]

def output {n : Nat} (mean scale : Input.Number)
    (points : Array GaussianBounds.Point) (radius : ℚ) (site : Fin n) : Option Numeric.Certificate :=
  if scale.rational = 0 then Numeric.certify mean
  else certify mean scale (GaussianSampler.output points radius site)

theorem program_law (mean scale : Input.Number) (n : Nat) (hn : 0 < n)
    (points : Array GaussianBounds.Point) (radius : ℚ) :
    (sampler mean scale n hn points radius).program.law =
      (Program.uniform n hn).law.map (output mean scale points radius) := by
  by_cases hs : scale.rational = 0
  · unfold sampler
    rw [dite_eq_left hs]
    change (Program.pure (Numeric.certify mean)).law = _
    rw [Program.law_pure]
    have he : output (n := n) mean scale points radius = fun _ => Numeric.certify mean := by
      funext site
      simp only [output, ite_eq_left hs]
    rw [he]
    exact (PMF.map_const _ _).symm
  · unfold sampler
    rw [dite_eq_right hs]
    change ((GaussianSampler.implementation n hn points radius).map (certify mean scale)).law = _
    rw [GaussianSampler.implementation_eq, Program.law_map, Program.law_map, PMF.map_comp]
    congr 1
    funext site
    simp only [Function.comp_def, output, ite_eq_right hs]

def failureCount (mean scale : Input.Number) (n : Nat)
    (points : Array GaussianBounds.Point) (radius : ℚ) : Nat :=
  (Finset.univ.filter (fun site : Fin n => none = output mean scale points radius site)).card

theorem failure_mass (mean scale : Input.Number) (n : Nat) (hn : 0 < n)
    (points : Array GaussianBounds.Point) (radius : ℚ) :
    (sampler mean scale n hn points radius).program.law none =
      (failureCount mean scale n points radius : ENNReal)/n := by
  classical
  rw [program_law, Program.law_uniform, PMF.map_apply, tsum_fintype]
  simp only [uniformLaw_apply]
  calc
    _ = ∑ site ∈ Finset.univ.filter (fun site : Fin n => none = output mean scale points radius site),
        (n : ENNReal)⁻¹ := by
      simp only [Finset.sum_filter]
      congr 1
      funext site
      split_ifs <;> rfl
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, failureCount, div_eq_mul_inv]

end Stochastic.GaussianFloat
