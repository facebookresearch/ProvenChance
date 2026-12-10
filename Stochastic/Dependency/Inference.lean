-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Dependency
public import Lean

@[expose] public section

namespace Stochastic.DependencyInference

open Lean

/-- The supported fragment has direct tape reads at fixed symbolic indices. The generated
evaluator receives only the inferred coordinates. Passing the tape to another
function, computing an index from a sample, and shadowing the tape binder are
rejected. Pure expressions and local copies are allowed. -/
meta def rewrite (fuel : Nat) (tape values : Name) (body : Syntax) :
    MacroM (Syntax × Array (TSyntax `term)) := do
  match fuel with
  | 0 => Macro.throwErrorAt body "dependency expression exceeds the nesting limit"
  | fuel + 1 =>
    if let `(term| $reader:ident $index:term) := body then
      if reader.getId == tape then
        let (_, nested) ← rewrite fuel tape values index
        unless nested.isEmpty do
          Macro.throwErrorAt index "a sampling index cannot depend on a tape read"
        let value := mkIdent values
        let result ← `(term| $value ⟨$index, by simp⟩)
        return (result, #[index])
    if body.isIdent && body.getId == tape then
      Macro.throwErrorAt body
        "a sampling tape may occur only in a direct read with a tape-independent index"
    match body with
    | .node info kind args =>
      let mut rewritten := #[]
      let mut sites := #[]
      for arg in args do
        let (arg', sites') ← rewrite fuel tape values arg
        rewritten := rewritten.push arg'
        sites := sites ++ sites'
      return (.node info kind rewritten, sites)
    | _ => return (body, #[])

syntax "dependencies% " "fun " ident " => " term : term

macro_rules
  | `(dependencies% fun $tape:ident => $body:term) => do
    let values ← Lean.Macro.addMacroScope `coordinates
    let (body', sites) ← rewrite 1024 tape.getId values body
    let coordinates := mkIdent values
    let transformed : TSyntax `term := ⟨body'⟩
    `(Stochastic.DependentValue.mk ([$sites,*] : List Nat).toFinset
      (fun $coordinates => $transformed) (by fun_prop))

end Stochastic.DependencyInference
