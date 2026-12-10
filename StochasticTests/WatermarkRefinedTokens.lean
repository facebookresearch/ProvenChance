-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.RefinedTokens
@[expose] public section
namespace WatermarkRefinedTokenNativeReference
open Stochastic

def tokenRegistry (window : Nat) (tokens : List UInt32) :
    IO (WatermarkRegistry.Registry WatermarkDetector.Context) := do
  match WatermarkRegistry.prepare (WatermarkDetector.contexts window tokens) with
  | none => throw (IO.userError "refined fixture context registry rejected")
  | some registry => return registry

def tokenCase (name : String) (window : Nat) (tokens : List UInt32) (W m count : Nat)
    (key : Array Nat) (expectedBits : Nat) : IO Unit := do
  unless key.size==W do throw (IO.userError "token fixture key count differs")
  let words : EntropyVector.Words key.size := fun i => UInt64.ofNat key[i.val]
  let trace ← IO.mkRef ([] : List Nat)
  let reader := fun requested : USize => do
    trace.modify (fun requests => requests ++ [requested.toNat])
    return EntropyVector.encode words
  let registry ← tokenRegistry window tokens
  let plan ← match WatermarkPolynomial.prepareTokens registry window tokens W m with
    | none => throw (IO.userError "token profile rejected")
    | some pair => pure pair
  unless plan.1+1==count do throw (IO.userError "token-context deduplication count differs")
  unless (WatermarkPolynomial.evaluateRefinedTokens registry window tokens key.size m words).map (fun p => p.toBits.toNat)==some expectedBits do
    throw (IO.userError "refined direct token bits differ")
  let actual ← WatermarkPolynomial.refinedTokensFromSource registry window tokens W m reader
  unless actual.map (fun p => p.toBits.toNat)==some expectedBits && (← trace.get)==[W*8] do
    throw (IO.userError "token detector bits or reader trace differ")
  IO.println s!"refined-watermark-token {name} contexts={count}"

def rejected (name : String) (window : Nat) (tokens : List UInt32) (W m : Nat) : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let registry ← tokenRegistry window tokens
  let actual ← WatermarkPolynomial.refinedTokensFromSource registry window tokens W m (fun _ => do
    calls.modify (·+1)
    pure ByteArray.empty)
  unless actual.isNone && (← calls.get)==0 do throw (IO.userError "rejected token plan reached reader")
  IO.println s!"refined-watermark-token-failure {name}"


def sourceFailure (name : String) (size : Nat) (raiseError : Bool) : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let registry ← tokenRegistry 1 [1,2,3]
  let failed ← try
    let _ ← WatermarkPolynomial.refinedTokensFromSource registry 1 [1,2,3] 2 1 (fun _ => do
      calls.modify (·+1)
      if raiseError then throw (IO.userError "injected refined token source failure")
      pure (ByteArray.mk (Array.replicate size 0)))
    pure false
  catch _ => pure true
  unless failed && (← calls.get)==1 do throw (IO.userError "refined token source error discarded")
  IO.println s!"refined-watermark-token-source-failure {name}"

def contentSensitivity : IO Unit := do
  let left : List UInt32 := [1,2,3]
  let right : List UInt32 := [7,9,11]
  let registry ← match WatermarkRegistry.prepare
      (WatermarkDetector.contexts 4 left ++ WatermarkDetector.contexts 4 right) with
    | none => throw (IO.userError "refined shared context registry rejected")
    | some value => pure value
  let rawKey : Array Nat :=
    #[10088960100073382629,3340163537697253082,14452679390030703311,7703882827688128164]
  let key : EntropyVector.Words rawKey.size := fun i => UInt64.ofNat rawKey[i.val]
  let a := WatermarkPolynomial.evaluateRefinedTokens registry 4 left rawKey.size rawKey.size key
  let b := WatermarkPolynomial.evaluateRefinedTokens registry 4 right rawKey.size rawKey.size key
  unless a.isSome && b.isSome && a.map Float.toBits != b.map Float.toBits do
    throw (IO.userError "refined detector is blind to same-length token content")
  let calls ← IO.mkRef ([] : List Nat)
  let reader := fun requested : USize => do
    calls.modify (· ++ [requested.toNat])
    return EntropyVector.encode key
  let fromLeft ← WatermarkPolynomial.refinedTokensFromSource registry 4 left rawKey.size rawKey.size reader
  let fromRight ← WatermarkPolynomial.refinedTokensFromSource registry 4 right rawKey.size rawKey.size reader
  unless fromLeft.map Float.toBits == a.map Float.toBits &&
      fromRight.map Float.toBits == b.map Float.toBits && (← calls.get) == [32,32] do
    throw (IO.userError "refined source detector differs from its content-sensitive pure detector")
  IO.println "refined-watermark-token content-sensitive-shared-registry"

def registryCase : IO Unit := do
  let key : Array Nat := #[10088960100073382629,3340163537697253082]
  let words : EntropyVector.Words key.size := fun i => UInt64.ofNat key[i.val]
  let registry ← match WatermarkRegistry.prepare ([99,10,30,20] : List Nat) with
    | none => throw (IO.userError "refined registry profile rejected")
    | some r => pure r
  let base ← match WatermarkPolynomial.prepare ([10,20,30,20,10] : List Nat) key.size 2 with
    | none => throw (IO.userError "refined registered document rejected")
    | some p => pure p
  let indexed ← match registry.planFor base.2 with
    | none => throw (IO.userError "registered contexts unexpectedly absent")
    | some p => pure p
  unless indexed.identifiers.toArray.map Fin.val==#[2,3,1] do
    throw (IO.userError "stable registry identifiers differ")
  unless (registry.evaluateRefined base.2 words).map (fun p => p.toBits.toNat)==some 4580047949110623513 do
    throw (IO.userError "refined stable registry bits differ")
  let missing ← match WatermarkPolynomial.prepare ([10,999] : List Nat) key.size 2 with
    | none => throw (IO.userError "missing-context document profile rejected")
    | some p => pure p
  unless (registry.evaluateRefined missing.2 words).isNone do
    throw (IO.userError "unregistered context obtained a detection")
  IO.println "refined-watermark-registry stable-identifiers"
  IO.println "refined-watermark-registry missing-context"

def run : IO Unit := do
  contentSensitivity
  tokenCase "window-zero" 0 (#[1,2,1,3,2].toList.map UInt32.ofNat) 2 2 3 #[10088960100073382629,3340163537697253082] 4580561553831396174
  tokenCase "repeated-history" 1 (#[1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2].toList.map UInt32.ofNat) 2 2 3 #[10088960100073382629,3340163537697253082] 4580561553831396174
  tokenCase "moment-history" 2 (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63].toList.map UInt32.ofNat) 4 4 64 #[10088960100073382629,3340163537697253082,14452679390030703311,7703882827688128164] 4607182418800017408
  tokenCase "maximum-window" 128 (#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1].toList.map UInt32.ofNat) 16 16 129 #[6204490082765445028,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131,7046029254386353131] 4558239209177432547
  rejected "empty" 0 [] 1 1
  rejected "window-limit" 129 [1] 1 1
  rejected "document-limit" 0 (List.replicate 4097 1) 1 1
  rejected "zero-key" 0 [1] 0 1
  rejected "key-limit" 0 [1] 17 1
  rejected "zero-moment" 0 [1] 1 0
  rejected "moment-limit" 0 [1] 1 2
  sourceFailure "short" 15 false
  sourceFailure "long" 17 false
  sourceFailure "exception" 16 true
  registryCase

end WatermarkRefinedTokenNativeReference
