-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Uniform
public import Stochastic.Analysis.CDFTransport.Basic
@[expose] public section
namespace Stochastic.UnitUniform
open Set MeasureTheory

theorem interval_closed_increment (a b : ℝ) (ordered : a≤b) :
    Probability.uniformUnit.measure.real (Iic b)-Probability.uniformUnit.measure.real (Iic a)≤b-a := by
  have difference : Iic b \ Iic a=Ioc a b := by
    ext x
    simp only [mem_sdiff,mem_Iic,mem_Ioc,not_le]
    exact and_comm
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr ordered) measurableSet_Iic,difference]
  calc
    _≤volume.real (Ioc a b) := ENNReal.toReal_mono (by simp)
      (Measure.restrict_le_self _)
    _=b-a := Real.volume_real_Ioc_of_le ordered

theorem interval_open_increment (a b : ℝ) (ordered : a≤b) :
    Probability.uniformUnit.measure.real (Iio b)-Probability.uniformUnit.measure.real (Iio a)≤b-a := by
  have difference : Iio b \ Iio a=Ico a b := by
    ext x
    simp only [mem_sdiff,mem_Iio,mem_Ico,not_lt]
    exact and_comm
  rw [← measureReal_sdiff (Iio_subset_Iio ordered) measurableSet_Iio,difference]
  calc
    _≤volume.real (Ico a b) := ENNReal.toReal_mono (by simp)
      (Measure.restrict_le_self _)
    _=b-a := Real.volume_real_Ico_of_le ordered

theorem closed_increments (radius : ℝ) (nonnegative : 0≤radius) (t : ℝ) :
    Probability.uniformUnit.measure.real (Iic (t+radius))-Probability.uniformUnit.measure.real (Iic t)≤radius ∧
    Probability.uniformUnit.measure.real (Iic t)-Probability.uniformUnit.measure.real (Iic (t-radius))≤radius := by
  constructor
  · simpa only [add_sub_cancel_left] using interval_closed_increment t (t+radius) (by linarith)
  · simpa only [sub_sub_cancel] using interval_closed_increment (t-radius) t (by linarith)

theorem open_increments (radius : ℝ) (nonnegative : 0≤radius) (t : ℝ) :
    Probability.uniformUnit.measure.real (Iio (t+radius))-Probability.uniformUnit.measure.real (Iio t)≤radius ∧
    Probability.uniformUnit.measure.real (Iio t)-Probability.uniformUnit.measure.real (Iio (t-radius))≤radius := by
  constructor
  · simpa only [add_sub_cancel_left] using interval_open_increment t (t+radius) (by linarith)
  · simpa only [sub_sub_cancel] using interval_open_increment (t-radius) t (by linarith)

end Stochastic.UnitUniform
