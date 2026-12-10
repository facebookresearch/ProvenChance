-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
@[expose] public section
namespace Stochastic.Verification.BinderMetadata
universe u v

theorem forall_explicit_implicit {α : Sort u} (β : α → Sort v) :
    ((x : α) → β x) = ({x : α} → β x) := rfl

theorem lambda_explicit_implicit {α : Sort u} {β : α → Sort v} (f : (x : α) → β x) :
    (fun (x : α) => f x) = (fun {x : α} => f x) := rfl

end Stochastic.Verification.BinderMetadata
