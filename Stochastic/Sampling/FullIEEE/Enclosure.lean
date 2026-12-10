-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.FullIEEE.Config
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.FullIEEESampler
open PartialCDFSearch

theorem ticketOutput_enclosure (cfg : Config) (ticket : Fin (2^256)) (i : Fin cells)
    (hi : ticketOutput cfg ticket = some i) :
    (cfg.bounds i.val).upper ≤ (ticket.val : ℚ)/2^256 ∧
      ((ticket.val : ℚ)+1)/2^256 ≤ (cfg.bounds (i.val+1)).lower := by
  have hraw := gated_output_sound cells 64 Numeric.IEEEFullGrid.cells_positive cfg.bounds
    cfg.tailBudget ticket i hi
  dsimp only [output] at hraw
  split_ifs at hraw with h
  have he := Option.some.inj hraw
  with_unfolding_all simpa only [he,Nat.cast_pow,Nat.cast_ofNat] using h

end Stochastic.FullIEEESampler
