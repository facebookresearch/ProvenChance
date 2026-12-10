-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Measurability.CountableOracle
public import Stochastic.Optional
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.Runtime
public import FloatLib.Numerics.Order.Bisection.Runtime
@[expose] public section
namespace Stochastic.CountableOracle
open MeasureTheory
open FloatLib.Floats.Formats.BinaryInterchange.Model.AlgebraicRounding

@[fun_prop] theorem measurable_firstRung {α : Type*} [MeasurableSpace α]
    (hit : α → Nat → Bool) (hHit : ∀ i, Measurable (fun x => hit x i))
    (limit fuel step : Nat) : Measurable (fun x => firstRung (hit x) limit fuel step) := by
  induction fuel generalizing step with
  | zero => simpa only [firstRung] using
      (measurable_const : Measurable (fun _ : α => (none : Option Nat)))
  | succ fuel ih =>
    by_cases hs : limit ≤ step
    · simpa only [firstRung,hs,↓reduceIte] using
        (measurable_const : Measurable (fun _ : α => (none : Option Nat)))
    · simp only [firstRung,hs,↓reduceIte]
      exact measurable_const.ite (hHit step (measurableSet_singleton true)) (ih (2*step))

@[fun_prop] theorem measurable_bisect {α : Type*} [MeasurableSpace α]
    (probe : α → Nat → Bool) (hProbe : ∀ i, Measurable (fun x => probe x i))
    (fuel lower upper : Nat) :
    Measurable (fun x => FloatLib.Numerics.bisect (probe x) fuel lower upper) := by
  induction fuel generalizing lower upper with
  | zero => simpa only [FloatLib.Numerics.bisect] using
      (measurable_const : Measurable (fun _ : α => lower))
  | succ fuel ih =>
    by_cases hs : lower+1 < upper
    · simp only [FloatLib.Numerics.bisect,hs,↓reduceIte]
      exact (ih ((lower+upper)/2) upper).ite
        (hProbe ((lower+upper)/2) (measurableSet_singleton true)) (ih lower ((lower+upper)/2))
    · simpa only [FloatLib.Numerics.bisect,hs,↓reduceIte] using
        (measurable_const : Measurable (fun _ : α => lower))

end Stochastic.CountableOracle
