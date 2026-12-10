-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.IIDFourth

@[expose] public section

namespace StochasticTests.IIDFourth

open Stochastic
open scoped BigOperators

def skew : Fin 3 → ℝ := ![-2,1,1]

theorem centered : (Program.uniform 3 (by decide)).expect skew = 0 := by
  rw [Program.expect_uniform]
  norm_num [skew,Fin.sum_univ_succ]

/-- The first moment is zero while the third is nonzero. An IID fourth-moment
proof that silently assumes symmetry would fail on this distribution. -/
theorem asymmetric : (Program.uniform 3 (by decide)).expect (fun x => skew x^3) = -2 := by
  rw [Program.expect_uniform]
  norm_num [skew,Fin.sum_univ_succ]

theorem second : (Program.uniform 3 (by decide)).expect (fun x => skew x^2) = 2 := by
  rw [Program.expect_uniform]
  norm_num [skew,Fin.sum_univ_succ]

theorem fourth : (Program.uniform 3 (by decide)).expect (fun x => skew x^4) = 6 := by
  rw [Program.expect_uniform]
  norm_num [skew,Fin.sum_univ_succ]

theorem two_draws : (Program.iid 2 (Program.uniform 3 (by decide))).expect
    (fun values => Stochastic.IIDFourth.total skew values^4) = 36 := by
  rw [Stochastic.IIDFourth.fourth _ _ _ centered,fourth,second]
  norm_num

end StochasticTests.IIDFourth
