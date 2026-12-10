-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.DualPolynomialKeys
@[expose] public section

namespace Stochastic.DualPolynomialKeys

/-- Partitioning one complete joint source gives the full conditional law of
two deterministic key uses, including an adaptive use of the second key. -/
theorem bind_law {n : Nat} {α : Type} (f : EntropyVector.Words n → EntropyVector.Words n → α) :
    (EntropyVector.seedProgram (2*n)).law.map (fun source => f (split n source 0) (split n source 1)) =
      (EntropyVector.seedProgram n).law.bind (fun left =>
        (EntropyVector.seedProgram n).law.map (f left)) := by
  have h := congrArg (fun law : PMF (Fin 2 → EntropyVector.Words n) =>
    law.map (fun keys => f (keys 0) (keys 1))) (split_law n)
  simp only [PMF.map_comp,Function.comp_def,Program.iid,Program.law_bind,
    Program.law_map,Program.law_pure,PMF.map_bind,PMF.pure_map,
    Fin.cons_zero] at h
  exact h

end Stochastic.DualPolynomialKeys
