-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Source
@[expose] public section

namespace SpeculativeFailureNativeReference
open Stochastic

def rejectProfile {M : Nat} (name : String) (p q : Vector Float M) (fuel : Nat) : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let result ← Speculative.floatFromWholeSource p q fuel (fun _ => do
    calls.modify (·+1)
    pure ByteArray.empty)
  unless result.isNone && (← calls.get)==0 do throw (IO.userError "invalid speculative profile reached entropy")
  IO.println s!"speculative-failure {name}"

def sourceFailure (name : String) (whole : Bool) (size : Nat) (raiseError : Bool) : IO Unit := do
  let p : Vector Float 2 := #v[1,3]
  let q : Vector Float 2 := #v[3,1]
  let plan ← match Speculative.prepareFloat p q 64 with
    | none => throw (IO.userError "valid speculative source profile rejected")
    | some plan => pure plan.toPlan
  let calls ← IO.mkRef (0 : Nat)
  let reader := fun _ : USize => do
    calls.modify (·+1)
    if raiseError then throw (IO.userError "injected entropy failure")
    return ByteArray.mk (Array.replicate size 0)
  let failed ← try
    if whole then
      let _ ← plan.fromWholeSource reader
      pure false
    else
      let _ ← plan.fromSource reader
      pure false
  catch _ => pure true
  unless failed && (← calls.get)==1 do throw (IO.userError "entropy failure discarded")
  IO.println s!"speculative-failure {name}"

def zeroDraft : IO Unit := do
  let p : Vector Float 2 := #v[1,0]
  let q : Vector Float 2 := #v[0,1]
  let checked ← match Speculative.prepareFloat p q 64 with
    | none => throw (IO.userError "zero-draft profile rejected")
    | some plan => pure plan.toPlan
  let calls ← IO.mkRef (0 : Nat)
  let result ← checked.correctFromSource 0 (fun _ => do
    calls.modify (·+1)
    pure ByteArray.empty)
  unless result.1.1.isNone && result.1.2==0 && (← calls.get)==0 do
    throw (IO.userError "impossible draft assigned a correction or read entropy")
  IO.println "speculative-failure impossible-draft"

def vocabularyBoundary : IO Unit := do
  let p : Vector Float 150000 := Vector.ofFn (fun i => if i.val==0 then 1 else 0)
  let calls ← IO.mkRef (0 : Nat)
  let result ← Speculative.floatFromSource p p 0 (fun _ => do
    calls.modify (·+1)
    pure ByteArray.empty)
  let expected := result.map (fun result => (result.1.1.map (fun value => value.output.val),result.1.2,result.2.requests))
  unless expected==some (some 0,0,0) && (← calls.get)==0 do
    throw (IO.userError "admitted vocabulary boundary failed or read entropy")
  IO.println "speculative-boundary vocabulary-150000"

def run : IO Unit := do
  rejectProfile "empty-alphabet" (#v[] : Vector Float 0) #v[] 64
  rejectProfile "vocabulary-limit" (Vector.replicate 150001 1) (Vector.replicate 150001 1) 64
  rejectProfile "fuel-limit" (#v[1,1] : Vector Float 2) #v[1,1] 4097
  rejectProfile "zero-target-total" (#v[0,0] : Vector Float 2) #v[1,1] 64
  rejectProfile "zero-draft-total" (#v[1,1] : Vector Float 2) #v[0,0] 64
  rejectProfile "negative-target" (#v[-1,1] : Vector Float 2) #v[1,1] 64
  rejectProfile "negative-draft" (#v[1,1] : Vector Float 2) #v[1,-1] 64
  rejectProfile "nan-target" (#v[Float.ofBits 9221120237041090560,1] : Vector Float 2) #v[1,1] 64
  rejectProfile "infinite-draft" (#v[1,1] : Vector Float 2) #v[Float.ofBits 9218868437227405312,1] 64
  sourceFailure "whole-short" true 15 false
  sourceFailure "whole-long" true 17 false
  sourceFailure "whole-exception" true 0 true
  sourceFailure "buffered-short" false 7 false
  sourceFailure "buffered-long" false 9 false
  sourceFailure "buffered-exception" false 0 true
  zeroDraft
  vocabularyBoundary

end SpeculativeFailureNativeReference
