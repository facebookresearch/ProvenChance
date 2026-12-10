-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianSmoothing.Pipeline
@[expose] public section

namespace Stochastic.GaussianSmoothing

def decodeCenter : (n : Nat) → (Fin n → Float) → Option (Fin n → ℚ)
  | 0,_ => some Fin.elim0
  | n+1,center => (Numeric.rationalValue (center 0)).bind (fun value =>
      (decodeCenter n (fun i => center i.succ)).map (Fin.cons value))

theorem decodeCenter_sound (n : Nat) : ∀ (center : Fin n → Float) (decoded : Fin n → ℚ),
    decodeCenter n center=some decoded → ∀ i,Numeric.rationalValue (center i)=some (decoded i) := by
  induction n with
  | zero => intro center decoded h i; exact Fin.elim0 i
  | succ n ih =>
      intro center decoded h
      cases head : Numeric.rationalValue (center 0) with
      | none => simp only [decodeCenter,head,Option.bind_none,reduceCtorEq] at h
      | some value =>
          cases tail : decodeCenter n (fun i => center i.succ) with
          | none => simp only [decodeCenter,head,tail,Option.bind_some,Option.map_none,reduceCtorEq] at h
          | some values =>
              have equality : Fin.cons value values=decoded := by
                simpa only [decodeCenter,head,tail,Option.bind_some,Option.map_some,Option.some.injEq] using h
              rw [← equality]
              intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · exact head
              · exact ih _ values tail j

structure Prepared (n : Nat) where
  center : Fin n → ℚ
  sigma : PositiveParameter

def prepare (n : Nat) (center : Fin n → Float) (sigma : Float) : Option (Prepared n) :=
  (PositiveParameter.fromFloat sigma).bind (fun scale =>
    (decodeCenter n center).map (fun decoded => ⟨decoded,scale⟩))

theorem prepare_sound (n : Nat) (center : Fin n → Float) (sigma : Float) (plan : Prepared n)
    (h : prepare n center sigma=some plan) :
    PositiveParameter.fromFloat sigma=some plan.sigma ∧
      ∀ i,Numeric.rationalValue (center i)=some (plan.center i) := by
  cases scale : PositiveParameter.fromFloat sigma with
  | none => simp only [prepare,scale,Option.bind_none,reduceCtorEq] at h
  | some value =>
      cases decoded : decodeCenter n center with
      | none => simp only [prepare,scale,decoded,Option.bind_some,Option.map_none,reduceCtorEq] at h
      | some values =>
          have equality : (⟨values,value⟩ : Prepared n)=plan := by
            simpa only [prepare,scale,decoded,Option.bind_some,Option.map_some,Option.some.injEq] using h
          rw [← equality]
          exact ⟨rfl,decodeCenter_sound n center values decoded⟩

def fromStoredSource (n : Nat) (center : Fin n → Float) (sigma : Float)
    (readBytes : USize → IO ByteArray) : IO (Fin n → Float) := do
  let some plan := prepare n center sigma
    | throw (IO.userError "Gaussian smoothing requires finite centers and a finite positive scale")
  GaussianVector.fromSource n (parameters plan.center plan.sigma) readBytes

end Stochastic.GaussianSmoothing
