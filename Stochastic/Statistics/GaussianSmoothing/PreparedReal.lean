-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.StoredSource
@[expose] public section
namespace Stochastic.GaussianSmoothing

theorem prepared_center_real (n : Nat) (center : Fin n → Float) (sigma : Float) (plan : Prepared n)
    (h : prepare n center sigma=some plan) (i : Fin n) :
    Numeric.IEEE.real (center i)=(plan.center i : ℝ) :=
  Numeric.IEEE.real_of_decode ((prepare_sound n center sigma plan h).2 i)

theorem prepared_scale_real (n : Nat) (center : Fin n → Float) (sigma : Float) (plan : Prepared n)
    (h : prepare n center sigma=some plan) : Numeric.IEEE.real sigma=(plan.sigma.value : ℝ) :=
  Numeric.IEEE.real_of_decode (PositiveParameter.float_value sigma plan.sigma
    (prepare_sound n center sigma plan h).1)

end Stochastic.GaussianSmoothing
