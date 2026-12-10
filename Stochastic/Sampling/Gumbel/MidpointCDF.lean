-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Midpoint
public import Stochastic.Statistics.Uniform.Increments
@[expose] public section
namespace Stochastic.GumbelMidpoint
open Set MeasureTheory

def program : Program Float := (Program.uniform (2^32) (Nat.two_pow_pos 32)).map point

theorem real_law : program.law.toMeasure.map Numeric.IEEE.real=
    Probability.uniformUnit.measure.map
      (fun x => Numeric.IEEE.real (point (UnitUniform.index (2^32) (Nat.two_pow_pos 32) x))) := by
  rw [program,Program.law_map,← PMF.toMeasure_map point _ (Measurable.of_discrete),
    Program.law_uniform,← UnitUniform.index_law (2^32) (Nat.two_pow_pos 32),
    Measure.map_map (Measurable.of_discrete) (UnitUniform.measurable_index _ _),
    Measure.map_map (Measurable.of_discrete) (by fun_prop)]
  rfl

theorem quantization (x : ℝ) (inside : x∈Ico (0 : ℝ) 1) :
    |Numeric.IEEE.real (point (UnitUniform.index (2^32) (Nat.two_pow_pos 32) x))-x|≤(1 : ℝ)/2^33 := by
  have lower := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ)≤(2^32 : Nat)) inside.1)
  have upper := Nat.lt_floor_add_one (((2^32 : Nat) : ℝ)*x)
  have index_value : (UnitUniform.index (2^32) (Nat.two_pow_pos 32) x).val=
      Nat.floor (((2^32 : Nat) : ℝ)*x) := by
    change Nat.floor (((2^32 : Nat) : ℝ)*x)%(2^32)=_
    exact Nat.mod_eq_of_lt (UnitUniform.floor_lt (2^32) (Nat.two_pow_pos 32) x inside)
  rw [point_real,index_value]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  norm_num at lower upper ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bounded : ∀ᵐ x ∂Probability.uniformUnit.measure,
    |Numeric.IEEE.real (point (UnitUniform.index (2^32) (Nat.two_pow_pos 32) x))-x|≤(1 : ℝ)/2^33 :=
  (ae_restrict_mem measurableSet_Ico).mono (fun x inside => quantization x inside)

/-- The concrete 32-bit midpoint Float sampler is within half a grid cell
of ideal uniform sampling at every open and closed threshold. -/
theorem closed_cdf (threshold : ℝ) :
    |(program.law.toMeasure.map Numeric.IEEE.real).real (Iic threshold)-
      Probability.uniformUnit.measure.real (Iic threshold)|≤(1 : ℝ)/2^33 := by
  rw [real_law]
  simpa only [Measure.map_id] using BoundedCDFTransport.closed Probability.uniformUnit.measure
    (fun x => Numeric.IEEE.real (point (UnitUniform.index (2^32) (Nat.two_pow_pos 32) x))) id
    (by fun_prop) measurable_id ((1 : ℝ)/2^33) ((1 : ℝ)/2^33) bounded
    (fun t => by simpa only [Measure.map_id] using UnitUniform.closed_increments ((1 : ℝ)/2^33) (by positivity) t)
    threshold

theorem open_cdf (threshold : ℝ) :
    |(program.law.toMeasure.map Numeric.IEEE.real).real (Iio threshold)-
      Probability.uniformUnit.measure.real (Iio threshold)|≤(1 : ℝ)/2^33 := by
  rw [real_law]
  simpa only [Measure.map_id] using BoundedCDFTransport.opened Probability.uniformUnit.measure
    (fun x => Numeric.IEEE.real (point (UnitUniform.index (2^32) (Nat.two_pow_pos 32) x))) id
    (by fun_prop) measurable_id ((1 : ℝ)/2^33) ((1 : ℝ)/2^33) bounded
    (fun t => by simpa only [Measure.map_id] using UnitUniform.open_increments ((1 : ℝ)/2^33) (by positivity) t)
    threshold

end Stochastic.GumbelMidpoint
