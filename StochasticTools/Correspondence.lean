-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Verification.Graph
public import Stochastic.Verification.Cache
public import Stochastic.Verification.Provenance
public import LeanExport.Parse
public import Lean.Environment

@[expose] public section

namespace StochasticTools.Correspondence

open Lean
open Stochastic.Verification

structure TraversalState where
  witnesses : Array Expr := #[]
  cached : Std.HashMap ExprKey Nat := {}

structure InternState where
  declaration : Name := .anonymous
  nodes : Array Node := #[]
  interned : Std.HashMap Node Nat := {}
  source : TraversalState := {}
  exported : TraversalState := {}
  readingExport : Bool := false

abbrev M := StateT InternState IO

def activeTraversal : M TraversalState := do
  let state ← get
  return if state.readingExport then state.exported else state.source

def modifyTraversal (f : TraversalState → TraversalState) : M Unit :=
  modify fun state => if state.readingExport then {state with exported := f state.exported}
    else {state with source := f state.source}

def rememberWitness (index : Nat) (expression : Expr) : M Unit := do
  let traversal ← activeTraversal
  if index < traversal.witnesses.size then return
  unless index = traversal.witnesses.size do
    throw (IO.userError s!"source/export declaration mismatch: {(← get).declaration}; non-contiguous witness graph")
  modifyTraversal fun traversal => {traversal with witnesses := traversal.witnesses.push expression}

def internNode (node : Node) (expression : Expr) : M Nat := do
  if let some index := (← get).interned[node]? then
    rememberWitness index expression
    return index
  let index := (← get).nodes.size
  unless node.children.all (fun child => child < index) do
    throw (IO.userError "non-topological logical expression graph")
  unless Node.decode node.encode = some node do
    throw (IO.userError "logical node codec rejected its encoding")
  modify fun state => { state with
    nodes := state.nodes.push node
    interned := state.interned.insert node index }
  rememberWitness index expression
  return index

def internUniverse (level : Lean.Level) : M Universe := do
  let some u := Universe.ofLean level | throw (IO.userError "universe metavariable in source/export")
  return u

/-- The source and parsed export share the canonical node table and retain
separate expression caches and witness arrays. Both witness graphs are checked.
Hash buckets only select candidates for proved structural comparison. -/
def internExpr (expression : Expr) : M Nat := do
  if let some index := (← activeTraversal).cached[(⟨expression⟩ : ExprKey)]? then return index
  let index ← match expression with
    | .bvar i => internNode (.bvar i) expression
    | .sort u => do internNode (.sort (← internUniverse u)) expression
    | .const n us => do internNode (.const n (← us.mapM internUniverse)) expression
    | .app f a => do internNode (.app (← internExpr f) (← internExpr a)) expression
    | .lam _ t b _ => do internNode (.lam (← internExpr t) (← internExpr b)) expression
    | .forallE _ t b _ => do internNode (.forallE (← internExpr t) (← internExpr b)) expression
    | .letE _ t v b _ => do internNode (.letE (← internExpr t) (← internExpr v) (← internExpr b)) expression
    | .lit (.natVal n) => internNode (.nat n) expression
    | .lit (.strVal s) => internNode (.string s) expression
    | .proj n i b => do internNode (.proj n i (← internExpr b)) expression
    | .mdata _ b => internExpr b
    | .mvar _ | .fvar _ => throw (IO.userError "open variable in source/export expression")
  modifyTraversal fun traversal => { traversal with cached := traversal.cached.insert ⟨expression⟩ index }
  return index

def internRoot (expression : Expr) : M Nat := do
  let index ← internExpr expression
  let state ← get
  let traversal ← activeTraversal
  unless checkRootWitness state.nodes traversal.witnesses expression index do
    throw (IO.userError "source/export root provenance mismatch")
  return index

def hintsField : ReducibilityHints → Field
  | .opaque => .text 8 "opaque"
  | .abbrev => .text 8 "abbrev"
  | .regular height => .nat 8 height.toNat

def safetyField : DefinitionSafety → Field
  | Lean.DefinitionSafety.safe => .text 9 "safe"
  | Lean.DefinitionSafety.unsafe => .text 9 "unsafe"
  | Lean.DefinitionSafety.partial => .text 9 "partial"

def quotientField : QuotKind → Field
  | .type => .text 16 "type"
  | .ctor => .text 16 "ctor"
  | .lift => .text 16 "lift"
  | .ind => .text 16 "ind"

/-- All fields serialized by leanexport 3.1.0 are compared, including bodies,
mutual-block membership, safety, reducibility and recursor computation rules. -/
def row (info : ConstantInfo) : M Row := do
  let type ← internRoot info.type
  let (kind, value, fields) ← match info with
    | .axiomInfo v => pure (0, none, [Field.bool 6 v.isUnsafe])
    | .defnInfo v => pure (1, some (← internRoot v.value),
        [Field.names 0 v.all, hintsField v.hints, safetyField v.safety])
    | .thmInfo v => pure (2, some (← internRoot v.value), [Field.names 0 v.all])
    | .opaqueInfo v => pure (3, some (← internRoot v.value),
        [Field.names 0 v.all, Field.bool 6 v.isUnsafe])
    | .quotInfo v => pure (4, none, [quotientField v.kind])
    | .inductInfo v => pure (5, none, [Field.names 0 v.all,
        Field.nat 1 v.numParams, Field.nat 2 v.numIndices, Field.names 3 v.ctors,
        Field.nat 4 v.numNested, Field.bool 5 v.isRec, Field.bool 6 v.isUnsafe,
        Field.bool 7 v.isReflexive])
    | .ctorInfo v => pure (6, none, [Field.names 10 [v.induct], Field.nat 11 v.cidx,
        Field.nat 1 v.numParams, Field.nat 12 v.numFields, Field.bool 6 v.isUnsafe])
    | .recInfo v => do
        let rules ← v.rules.mapM fun r => do
          pure (Field.rule r.ctor r.nfields (← internRoot r.rhs))
        pure (7, none, [Field.names 0 v.all, Field.nat 1 v.numParams,
          Field.nat 2 v.numIndices, Field.nat 13 v.numMotives, Field.nat 14 v.numMinors,
          Field.bool 15 v.k, Field.bool 6 v.isUnsafe] ++ rules)
  return { name := info.name, levels := info.levelParams, kind, type, value, fields }

def compareModules (targets : Array Name) (exportPath reportPath : System.FilePath) : IO Unit := do
  let progress := (← IO.getEnv "PROVENCHANCE_COMPARE_PROGRESS") == some "1"
  if progress then IO.eprintln "compare/import begin"
  initSearchPath (← findSysroot)
  let env ← importModules (targets.map fun target => {module := target}) {}
    (level := OLeanLevel.private) (loadExts := false)
  if progress then IO.eprintln "compare/parse begin"
  let stream ← IO.FS.Handle.mk exportPath .read
  let exported ← LeanExport.parseStream (IO.FS.Stream.ofHandle stream)
  if progress then IO.eprintln s!"compare/parse complete ({exported.constOrder.size} declarations)"
  let expected := env.constants.fold (init := #[]) fun names name info =>
    match env.getModuleIdxFor? name with
    | none => names
    | some index =>
      if targets.contains env.header.moduleNames[index.toNat]! && !info.isUnsafe && !info.isPartial
      then names.push name else names
  for name in expected do
    unless exported.constMap.contains name do
      throw (IO.userError s!"source declaration missing from export: {name}")
  -- Constant references carry names, not indices in this expression graph.
  -- Each declaration can therefore use a fresh graph without changing the
  -- comparison of any type, body, recursor rule, or declaration field.
  -- Check both witness graphs before releasing that declaration's caches.
  let mut logicalNodes := 0
  let mut maximumDeclarationNodes := 0
  for name in exported.constOrder do
    let some original := env.find? name | throw (IO.userError s!"export contains unknown declaration: {name}")
    let some parsed := exported.constMap[name]? | throw (IO.userError s!"export order has no declaration: {name}")
    let (_, state) ← (do
      if progress then liftM (IO.eprintln s!"compare/source {name}")
      modify fun state => {state with readingExport := false}
      let sourceRow ← row original
      if progress then liftM (IO.eprintln s!"compare/export {name}")
      modify fun state => {state with readingExport := true}
      let exportedRow ← row parsed
      unless checkRow sourceRow exportedRow do
        throw (IO.userError s!"source/export declaration mismatch: {name}")
      : M Unit).run {declaration := name}
    unless checkWitnessGraph state.nodes state.source.witnesses do
      throw (IO.userError s!"source logical graph failed its expression provenance check: {name}")
    unless checkWitnessGraph state.nodes state.exported.witnesses do
      throw (IO.userError s!"export logical graph failed its expression provenance check: {name}")
    logicalNodes := logicalNodes + state.nodes.size
    maximumDeclarationNodes := max maximumDeclarationNodes state.nodes.size
  let report := Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("modules", toJson (targets.map Name.toString)),
    ("owned_declarations", toJson expected.size),
    ("dependency_closure_declarations", toJson exported.constOrder.size),
    ("logical_expression_nodes", toJson logicalNodes),
    ("logical_expression_node_count_scope", toJson "sum of per-declaration graphs; shared nodes may recur"),
    ("maximum_declaration_logical_expression_nodes", toJson maximumDeclarationNodes),
    ("topological_graph_checked", toJson true),
    ("source_expression_provenance_checked", toJson true),
    ("separate_export_expression_provenance_checked", toJson true),
    ("comparison", toJson "exact structural nodes; per-declaration shared canonical graphs"),
    ("erased_annotations", toJson (["binder display names", "binder annotations", "metadata", "let non-dependency hint"] : List String)),
    ("passed", toJson true)]
  IO.FS.writeFile reportPath (report.pretty ++ "\n")

end StochasticTools.Correspondence
