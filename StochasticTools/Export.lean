-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import LeanExport.Basic
public import Lean.Environment
public import StochasticTools.Correspondence
public import StochasticTools.Witness
public import StochasticTools.FiniteWitness
public import StochasticTools.BitWitness

@[expose] public section

namespace StochasticTools.Export

open Lean

/-- Structural names preserve escaped identifiers and numeric components. -/
def nameParts : Name → List Json
  | .anonymous => []
  | .str parent value => nameParts parent ++ [Json.mkObj [("str", toJson value)]]
  | .num parent value => nameParts parent ++ [Json.mkObj [("num", toJson value)]]

def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Export every logical declaration owned by the requested modules, including
unused private declarations, and its complete dependency closure. Lean-generated
unsafe and partial compiler implementations are inventoried separately: they
are outside the logical kernel, and independent kernels cannot check them.
Export name IDs avoid ambiguous string names in the coverage check. -/
def exportModules (targets : Array Name) (inventoryPath : System.FilePath)
    (priorityModules : Array Name := #[]) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (targets.map fun target => {module := target}) {}
    (level := OLeanLevel.private) (loadExts := false)
  let entries := env.constants.fold (init := #[]) fun entries name info =>
    match env.getModuleIdxFor? name with
    | none => entries
    | some index =>
      let origin := env.header.moduleNames[index.toNat]!
      if targets.contains origin then entries.push (name, info, origin) else entries
  -- LeanExport shares expressions modulo kernel-irrelevant binder annotations.
  -- Preserve the order of already frozen modules before adding new owners.
  -- Every owned declaration is still exported, including the new modules.
  let entries := entries.toList.mergeSort (fun a b =>
    let pa := priorityModules.contains a.2.2
    let pb := priorityModules.contains b.2.2
    if pa == pb then a.1.toString ≤ b.1.toString else pa)
  if entries.isEmpty && targets.any (fun target =>
      target != `ProvenChance && target != `Stochastic && target != `StochasticTests) then
    throw (IO.userError "requested modules exported no declarations")
  LeanExport.M.run env do
    LeanExport.initState env
    LeanExport.dumpMetadata
    let logical := entries.filter fun (_, info, _) => !info.isUnsafe && !info.isPartial
    for (name, _, _) in logical do
      LeanExport.dumpConstant name
    let state ← get
    let declarations ← logical.toArray.mapM fun (name, info, origin) => do
      let some index := state.visitedNames[name]?
        | throw (IO.userError s!"export omitted {name}")
      pure <| Json.mkObj [
        ("name", toJson name.toString), ("id", toJson index),
        ("name_parts", toJson (nameParts name)),
        ("module", toJson origin.toString), ("kind", toJson (declarationKind info)),
        ("unsafe", toJson info.isUnsafe)]
    let compilerHelpers := entries.toArray.filterMap fun (name, info, origin) =>
      if info.isUnsafe || info.isPartial then some <| Json.mkObj [
        ("name", toJson name.toString), ("module", toJson origin.toString),
        ("name_parts", toJson (nameParts name)),
        ("kind", toJson (declarationKind info)),
        ("unsafe", toJson info.isUnsafe), ("partial", toJson info.isPartial)]
      else none
    let inventory := Json.mkObj [
      ("schema_version", toJson (2 : Nat)),
      ("modules", toJson (targets.map Name.toString)),
      ("declarations", Json.arr declarations),
      ("compiler_helpers", Json.arr compilerHelpers)]
    IO.FS.writeFile inventoryPath (inventory.pretty ++ "\n")

end StochasticTools.Export

public def main (args : List String) : IO UInt32 := do
  match args with
  | "--priority-modules" :: priority :: inventory :: modules@(_ :: _) =>
      let encoded ← IO.FS.readFile priority
      let value : Lean.Json ← match Lean.Json.parse encoded with
        | .error error => throw (IO.userError s!"invalid module priority JSON: {error}")
        | .ok value => pure value
      let priorityNames : Array String ← match Lean.fromJson? value with
        | .error error => throw (IO.userError s!"invalid module priority names: {error}")
        | .ok names => pure names
      StochasticTools.Export.exportModules (modules.toArray.map String.toName) inventory
        (priorityNames.map String.toName)
      return 0
  | ["--trace-bit", algorithm, parameter, words, report] =>
      StochasticTools.BitWitness.trace algorithm parameter words report
      return 0
  | ["--trace-mean", input, samples, seed, report] =>
      StochasticTools.Witness.meanTrace input samples seed report
      return 0
  | ["--trace-finite-mean", input, samples, seed, report] =>
      StochasticTools.FiniteWitness.meanTrace input samples seed report
      return 0
  | ["--trace-finite-sgd", input, samples, seed, initial, report] =>
      StochasticTools.FiniteWitness.sgdTrace input samples seed initial report
      return 0
  | "--compare" :: exported :: report :: modules@(_ :: _) =>
      StochasticTools.Correspondence.compareModules
        (modules.toArray.map String.toName) exported report
      return 0
  | inventory :: modules@(_ :: _) =>
      StochasticTools.Export.exportModules (modules.toArray.map String.toName) inventory
      return 0
  | _ =>
      IO.eprintln "usage: stochastic_export INVENTORY.json MODULE ...\n       stochastic_export --compare EXPORT.ndjson REPORT.json MODULE ..."
      return 2
