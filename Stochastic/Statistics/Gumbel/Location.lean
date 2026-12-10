-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Gumbel.Lipschitz
@[expose] public section
namespace Stochastic.GumbelIdeal
open Set MeasureTheory

theorem cdf_location_difference (a b t : ℝ) :
    |Real.exp (-Real.exp (a-t))-Real.exp (-Real.exp (b-t))|≤|a-b| := by
  have h := cdf_difference b (t+b-a) t
  simp only [show b-(t+b-a)=a-t from by ring,show (t+b-a)-t=b-a from by ring] at h
  exact h.trans_eq (abs_sub_comm b a)

theorem closed_location_difference (a b t : ℝ) :
    |(score a).real (Iic t)-(score b).real (Iic t)|≤|a-b| := by
  simpa only [closed_cdf] using cdf_location_difference a b t

theorem open_location_difference (a b t : ℝ) :
    |(score a).real (Iio t)-(score b).real (Iio t)|≤|a-b| := by
  simpa only [open_cdf] using cdf_location_difference a b t

end Stochastic.GumbelIdeal
