-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Prepared
@[expose] public section
namespace Stochastic.GumbelMidpoint

theorem Profile.byte_budget_fits {n : Nat} (profile : Profile n) : (n+1)*8<USize.size :=
  profile.byte_budget.trans_lt ((by decide : 1200000<2^32).trans_le USize.le_size)

def Profile.requestedBytes {n : Nat} (profile : Profile n) : USize :=
  USize.ofNatLT ((n+1)*8) profile.byte_budget_fits

theorem Profile.requestedBytes_exact {n : Nat} (profile : Profile n) :
    profile.requestedBytes.toNat=(n+1)*8 := by
  rw [Profile.requestedBytes,USize.toNat_ofNatLT]

end Stochastic.GumbelMidpoint
