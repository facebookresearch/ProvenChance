-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Continuous.Source
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ContinuousSampling.Algorithm
open scoped ENNReal
variable {α : Type*}

/-- The compiler produces a rational all-event error budget for the actual
algorithm. Only the rational fields are relevant to execution; soundness is
an erased proof derived from the checked uniform draw budget. -/
def distanceCertificate (program : Algorithm α) (count : Nat) (h : Budget program count) :
    LawCertificate (compile program).law (idealLaw program) where
  scale := 1
  slack := (count : ℚ)*(1/2^128)
  scale_nonneg := by norm_num
  slack_nonneg := mul_nonneg (Nat.cast_nonneg count) (by positivity)
  sound := by
    have hcast : ENNReal.ofReal (((count : ℚ)*(1/2^128) : ℚ) : ℝ) =
        (count : ENNReal)*ENNReal.ofReal (1/2^128) := by
      push_cast
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg count), ENNReal.ofReal_natCast]
    simpa only [Rat.cast_one, ENNReal.ofReal_one, hcast] using (budget_laws h).1

end Stochastic.ContinuousSampling.Algorithm
