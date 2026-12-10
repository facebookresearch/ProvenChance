-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BitProgram
@[expose] public section
namespace Stochastic.BitProgram

theorem program_map_law {α β : Type} {n : Nat} (f : α → β) (p : BitProgram α n) :
    (program (p.map f)).law=(program p).law.map f := by
  rw [← value_law,← value_law,PMF.map_comp]
  apply congrArg (Program.iid n Program.coin).law.map
  funext bits
  rw [run_map]
  rfl

end Stochastic.BitProgram
