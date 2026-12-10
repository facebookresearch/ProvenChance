-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.SeededTrials

@[expose] public section

namespace StochasticTests.Certification

open Stochastic

example : BinomialCDF.integerEvaluate 4 1 (1/2) = 5/16 := by with_unfolding_all decide
example : BinomialCDF.integerEvaluate 16 4 (1/3) = 180224/531441 := by with_unfolding_all decide

example : ClopperPearson.interval 0 0 (1/20) 16 = ⟨1,1⟩ := by decide
example : ClopperPearson.interval 16 16 (1/20) 16 = ⟨1,1⟩ := by decide

set_option maxRecDepth 8192 in
example : ClopperPearson.interval 4 1 (1/20) 16 = ⟨49243/65536,12311/16384⟩ := by
  with_unfolding_all decide

def source : EntropyVector.Words 6 := ![1,0,0,1,3,0]
def trial (words : EntropyVector.Words 2) : Bool :=
  ((words 0).toNat+(words 1).toNat) % 2 == 1

example : (SeededTrials.nativeCount 3 2 trial source).val = 3 := by decide
example : SeededTrials.blockEquiv 3 2 source 0 1 = 0 := by decide
example : SeededTrials.blockEquiv 3 2 source 1 0 = 0 := by decide
example : SeededTrials.blockEquiv 3 2 source 2 0 = 3 := by decide

example (algorithm : EntropyVector.Words 2 → Bool) :
    (EntropyVector.seedProgram 6).law.map (SeededTrials.nativeCount 3 2 algorithm) =
      (BinomialTrials.program 3 (SeededTrials.referenceTrial 2 algorithm)).law :=
  SeededTrials.count_law 3 2 algorithm

end StochasticTests.Certification
