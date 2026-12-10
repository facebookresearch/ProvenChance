-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.IEEEUniformMass
public import Stochastic.Sampling.BitEntropyExact

@[expose] public section

namespace Stochastic.IEEEPrefixProgram

open MeasureTheory
open scoped ENNReal

set_option exponentiation.threshold 2048

theorem expected_queries :
    (BitProgram.evaluation uniform).expect (fun result => (result.2 : ℝ)) =
      54-2/(2^1022 : ℝ) := by
  rw [BitProgram.expect_of_map_law (Program.iid 1074 Program.coin) (BitProgram.run uniform)
    (BitProgram.evaluation uniform) (BitProgram.law uniform) (fun result => (result.2 : ℝ))]
  simp only [Function.comp_def,uniform,BitProgram.run_map,run_sampler]
  exact IEEEPrefixUniform.expected_cost 1022

theorem entropy_eq_queries :
    BitProgram.entropy (BitProgram.program uniform).law =
      (BitProgram.evaluation uniform).expect (fun result => (result.2 : ℝ)) := by
  apply BitProgram.entropy_eq_word_queries uniform (w := 17) (by decide)
  intro source
  rw [run_uniform_result]
  exact IEEEUniform.prefix_self_mass source

theorem rounded_entropy :
    BitProgram.entropy IEEEUniform.downFloatProgram.law = 54-2/(2^1022 : ℝ) := by
  rw [← IEEEUniform.prefix_program_law,entropy_eq_queries,expected_queries]

/-- Every bounded fair-bit program with this complete binary64 output law
uses at least as many expected queries as the buffered prefix sampler. -/
theorem optimal_queries {n : Nat} (candidate : BitProgram Float n)
    (hlaw : (BitProgram.program candidate).law = IEEEUniform.downFloatProgram.law) :
    54-2/(2^1022 : ℝ) ≤ (BitProgram.evaluation candidate).expect (fun result => (result.2 : ℝ)) := by
  rw [← rounded_entropy,← hlaw]
  exact BitProgram.entropy_le_queries candidate

end Stochastic.IEEEPrefixProgram
