-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.BinaryLaw
@[expose] public section
namespace Stochastic.WatermarkWindow
open scoped ENNReal

/-- Admission retains every query, address and source allocation bound.
The runtime retains only the recent-context cache and emitted history. -/
structure Plan (C : Nat) (Token : Type) where
  words : Nat
  horizon : Nat
  window : Nat
  context : List Token → Fin C
  kernel : List Token → Fin BinaryGenerator.cardinal → Token
  wordsBound : words≤EntropyVector.maxWords
  addressBound : C+horizon≤BinaryGenerator.cardinal
  queryBound : horizon≤words*2
  coefficientBound : words*2≤BinaryGenerator.cardinal
  windowBound : window≤EntropyVector.maxWords*2

def prepare {C : Nat} {Token : Type} (words horizon window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Fin BinaryGenerator.cardinal → Token) :
    Except String (Plan C Token) :=
  if hWords : words≤EntropyVector.maxWords then
    if hAddress : C+horizon≤BinaryGenerator.cardinal then
      if hQueries : horizon≤words*2 then
        if hCoefficients : words*2≤BinaryGenerator.cardinal then
          if hWindow : window≤EntropyVector.maxWords*2 then
            .ok ⟨words,horizon,window,context,kernel,hWords,hAddress,hQueries,hCoefficients,hWindow⟩
          else .error "window cache exceeds the 8192-context admission bound"
        else .error "polynomial coefficient count exceeds the binary-field domain"
      else .error "generation horizon exceeds the exact polynomial query budget"
    else .error "context and time address blocks exceed the binary-field domain"
  else .error "window generator entropy exceeds 4096 complete words"

def Plan.generate {C : Nat} {Token : Type} (plan : Plan C Token)
    (source : EntropyVector.Words plan.words) : List Token :=
  output plan.horizon plan.window plan.context plan.kernel (@binaryKey plan.words C source)

def Plan.fromSource {C : Nat} {Token : Type} (plan : Plan C Token)
    (readBytes : USize → IO ByteArray) : IO (List Token) := do
  let source ← EntropyVector.fromSource readBytes plan.words
  return plan.generate source

/-- Validate the entire profile before requesting any key entropy. Reader
errors and malformed full-word requests remain visible to the caller. -/
def fromCheckedSource {C : Nat} {Token : Type} (words horizon window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Fin BinaryGenerator.cardinal → Token)
    (readBytes : USize → IO ByteArray) : IO (List Token) := do
  match prepare words horizon window context kernel with
  | .error reason => throw (IO.userError reason)
  | .ok plan => plan.fromSource readBytes

/-- The implemented bounded-cache output has all-event model error at most
the proved actual escape probability under its complete-word reference law. -/
theorem Plan.model_bound {C : Nat} {Token : Type} (plan : Plan C Token) :
    LawApproximation ((EntropyVector.seedProgram plan.words).law.map plan.generate)
      (modelOutput plan.horizon plan.window plan.context plan.kernel
        (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive)) 1
      ((EntropyVector.seedProgram plan.words).law.toOuterMeasure
        {source | escape plan.horizon plan.window plan.context plan.kernel (@binaryKey plan.words C source)=true}) :=
  binary_window_model_bound plan.horizon plan.window plan.context plan.kernel
    plan.addressBound plan.queryBound plan.coefficientBound

theorem Plan.full_window_law {C : Nat} {Token : Type} (plan : Plan C Token)
    (full : plan.horizon≤plan.window) :
    (EntropyVector.seedProgram plan.words).law.map plan.generate=
      modelOutput plan.horizon plan.window plan.context plan.kernel
        (uniformLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive) :=
  binary_full_window_law plan.horizon plan.window plan.context plan.kernel
    plan.addressBound plan.queryBound plan.coefficientBound full

end Stochastic.WatermarkWindow
