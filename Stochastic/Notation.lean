-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Program
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Stochastic

/-- Uniform sampling notation; positivity is checked by Lean. -/
syntax "sample[" term "]" : term
macro_rules
  | `(sample[$n]) => `(Stochastic.Program.uniform $n (by positivity))

/-- Lean's complete `do` grammar for finite executable random programs. This
supports pattern binds, conditionals, matches, and finite `for` loops through
the standard lawful `Program` monad. -/
syntax "rand " "do " doSeq : term
macro_rules
  | `(rand do $body:doSeq) => `(show Stochastic.Program _ from do $body)

end Stochastic
