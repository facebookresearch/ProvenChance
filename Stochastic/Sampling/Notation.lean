-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Certified
public import Lean

@[expose] public section

namespace Stochastic.Compiler

open Lean

/-- A supported compilation block names ideal and executable values separately.
Its fixed samplers are independent; adaptive sampling uses `Sampler.bind` and
its conditional coupling certificate. The final relation is proved by Lean. -/
declare_syntax_cat compiledSeq
syntax "return " "(" term ", " term ")" : compiledSeq
syntax "let " "(" ident ", " ident ")" " ← " term "; " compiledSeq : compiledSeq
syntax "compiled% " compiledSeq " satisfying " term " using " term : term

structure Binding where
  ideal : TSyntax `ident
  native : TSyntax `ident
  path : Array Bool

structure Parsed where
  source : TSyntax `term
  bindings : Array Binding
  ideal : TSyntax `term
  native : TSyntax `term

meta def parse (fuel : Nat) (sequence : TSyntax `compiledSeq) : MacroM Parsed := do
  match fuel with
  | 0 => Macro.throwErrorAt sequence "compilation block exceeds the nesting limit"
  | fuel+1 =>
    match sequence with
    | `(compiledSeq| let ($x:ident, $y:ident) ← $source:term; return ($ideal:term, $native:term)) =>
      return ⟨source, #[⟨x, y, #[]⟩], ideal, native⟩
    | `(compiledSeq| let ($x:ident, $y:ident) ← $source:term; $rest:compiledSeq) =>
      let tail ← parse fuel rest
      let combined ← `(term| Stochastic.Sampler.pair $source $(tail.source))
      return ⟨combined, #[⟨x, y, #[true]⟩] ++ tail.bindings.map
        (fun b => {b with path := #[false] ++ b.path}), tail.ideal, tail.native⟩
    | _ => Macro.throwErrorAt sequence "a compilation block needs at least one certified sampler"

meta def rejectNames (fuel : Nat) (names : Array Name) (expression : Syntax) (message : String) :
    MacroM Unit := do
  match fuel with
  | 0 => Macro.throwErrorAt expression "compiled expression exceeds the nesting limit"
  | fuel+1 =>
    if expression.isIdent && names.contains expression.getId then
      Macro.throwErrorAt expression message
    for argument in expression.getArgs do rejectNames fuel names argument message

meta def bindValues (root : TSyntax `ident) (bindings : Array Binding) (ideal : Bool)
    (body : TSyntax `term) : MacroM (TSyntax `term) := do
  let mut body := body
  for binding in bindings.reverse do
    let mut value : TSyntax `term ← `(term| $root)
    for side in binding.path do
      value ← if side then `(term| ($value).1) else `(term| ($value).2)
    let name := if ideal then binding.ideal else binding.native
    body ← `(term| let $name := $value; $body)
  return body

macro_rules
  | `(compiled% $sequence:compiledSeq satisfying $relation:term using $proof:term) => do
    let parsed ← parse 1024 sequence
    let ideals := parsed.bindings.map (fun b => b.ideal.getId)
    let natives := parsed.bindings.map (fun b => b.native.getId)
    let names := ideals ++ natives
    if names.toList.eraseDups.length != names.size then
      Macro.throwErrorAt sequence "compiled value names must be distinct"
    rejectNames 1024 names parsed.source
      "fixed sampler expressions cannot depend on earlier samples; use a certified continuation"
    rejectNames 1024 natives parsed.ideal "an ideal expression cannot use an executable sample"
    rejectNames 1024 ideals parsed.native "an executable expression cannot use an ideal sample"
    let idealRoot := mkIdent (← Macro.addMacroScope `idealValues)
    let nativeRoot := mkIdent (← Macro.addMacroScope `nativeValues)
    let idealBody ← bindValues idealRoot parsed.bindings true parsed.ideal
    let nativeBody ← bindValues nativeRoot parsed.bindings false parsed.native
    `(term| Stochastic.Sampler.map $relation $(parsed.source)
      (fun $idealRoot => $idealBody) (fun $nativeRoot => $nativeBody)
      (by stoch_measurability) (by stoch_measurability)
      (by
        first
        | exact _root_.measurableSet_le (by fun_prop) (by fun_prop)
        | exact _root_.measurableSet_lt (by fun_prop) (by fun_prop)
        | stoch_measurability) $proof)

end Stochastic.Compiler
