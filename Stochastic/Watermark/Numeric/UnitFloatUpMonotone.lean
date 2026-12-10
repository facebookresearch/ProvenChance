-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.RefinedExecution
public import Stochastic.Watermark.Numeric.UnitFloatUpOrder
@[expose] public section

namespace Stochastic.Numeric.UnitFloatUp
open IEEEUnit

theorem code_monotone (left right : Input) (h : left.rational ≤ right.rational) : code left ≤ code right :=
  minimal left (code right) (h.trans (upward right))

end Stochastic.Numeric.UnitFloatUp
