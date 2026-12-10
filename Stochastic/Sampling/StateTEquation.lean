-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.UntilStateT
@[expose] public section
namespace Stochastic.CFTP

theorem stateT_bind_apply {α β : Type} (first : StateT Nat Option α)
    (next : α → StateT Nat Option β) (position : Nat) :
    (first >>= next) position = (first position).bind (fun result => next result.1 result.2) := rfl

theorem stateT_pure_apply {α : Type} (value : α) (position : Nat) :
    (pure value : StateT Nat Option α) position = some (value,position) := rfl

end Stochastic.CFTP
