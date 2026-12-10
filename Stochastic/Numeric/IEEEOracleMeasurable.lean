-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Measurability.BoundedOracle
public import Stochastic.Numeric.IEEESigned.Interior
@[expose] public section
namespace Stochastic.IEEEOracleMeasurable
open MeasureTheory CountableOracle
open FloatLib.Floats.Formats.BinaryInterchange
open Model.AlgebraicRounding

instance orderingMeasurableSpace : MeasurableSpace Ordering := ⊤
instance orderingDiscrete : DiscreteMeasurableSpace Ordering := ⟨fun _ => trivial⟩
instance modelMeasurableSpace (fmt : FloatFormat) : MeasurableSpace (Model fmt) := ⊤
instance modelDiscrete (fmt : FloatFormat) : DiscreteMeasurableSpace (Model fmt) := ⟨fun _ => trivial⟩

theorem measurable_real_cmp (q : ℚ) : Measurable (fun x : ℝ => cmp x (q : ℝ)) := by
  unfold cmp cmpUsing
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

section Oracle
variable {α : Type*} [MeasurableSpace α]
variable (oracle : α → ℚ → Ordering) (hm : ∀ q, Measurable (fun x => oracle x q))
include hm

theorem measurable_above (fmt : FloatFormat) :
    Measurable (fun x => (powerBounds fmt (oracle x)).above) := by
  dsimp only [powerBounds]
  have hh : ∀ n : Nat, Measurable (fun x => decide (oracle x (powerOfTwo n) = .lt)) := by
    intro n
    exact (Measurable.of_discrete (f := fun o : Ordering => decide (o = .lt))).comp (hm _)
  have hr := measurable_firstRung _ hh (upperExponent fmt).toNat
    ((upperExponent fmt).toNat.log2+1) 1
  have hunit : MeasurableSet {x | oracle x (powerOfTwo 0) = .lt} := by
    simpa only [Set.preimage,Set.mem_singleton_iff] using
      hm (powerOfTwo 0) (measurableSet_singleton (.lt : Ordering))
  exact measurable_const.ite hunit
    ((Measurable.of_discrete (f := fun n : Option Nat => n.map Int.ofNat)).comp hr)

theorem measurable_below (fmt : FloatFormat) :
    Measurable (fun x => (powerBounds fmt (oracle x)).below) := by
  dsimp only [powerBounds]
  have hh : ∀ n : Nat, Measurable (fun x => decide (oracle x (powerOfTwo (-(n : Int))) = .gt)) := by
    intro n
    exact (Measurable.of_discrete (f := fun o : Ordering => decide (o = .gt))).comp (hm _)
  have hr := measurable_firstRung _ hh (-lowerExponent fmt).toNat
    ((-lowerExponent fmt).toNat.log2+1) 1
  have hunit : MeasurableSet {x | oracle x (powerOfTwo 0) = .gt} := by
    simpa only [Set.preimage,Set.mem_singleton_iff] using
      hm (powerOfTwo 0) (measurableSet_singleton (.gt : Ordering))
  exact measurable_const.ite hunit
    ((Measurable.of_discrete (f := fun n : Option Nat => n.map (fun (r : Nat) => -(r : Int)))).comp hr)

theorem measurable_bounds_compare (fmt : FloatFormat) (exponent : α → Int)
    (he : Measurable exponent) :
    Measurable (fun x => (powerBounds fmt (oracle x)).compare (oracle x) (exponent x)) := by
  have ha : Measurable (fun x => (powerBounds fmt (oracle x)).above.any
      (fun rung => decide (rung ≤ exponent x))) :=
    (Measurable.of_discrete (f := fun p : Option Int × Int =>
      p.1.any (fun r => decide (r ≤ p.2)))).comp ((measurable_above oracle hm fmt).prodMk he)
  have hb : Measurable (fun x => (powerBounds fmt (oracle x)).below.any
      (fun rung => decide (exponent x ≤ rung))) :=
    (Measurable.of_discrete (f := fun p : Option Int × Int =>
      p.1.any (fun r => decide (p.2 ≤ r)))).comp ((measurable_below oracle hm fmt).prodMk he)
  have hq : Measurable (fun x => powerOfTwo (exponent x)) :=
    (Measurable.of_discrete (f := powerOfTwo)).comp he
  have hr := measurable_query oracle hm _ hq
  dsimp only [PowerBounds.compare]
  exact measurable_const.ite (ha (measurableSet_singleton true))
    (measurable_const.ite (hb (measurableSet_singleton true)) hr)

theorem measurable_binade (fmt : FloatFormat) :
    Measurable (fun x => binade fmt (oracle x)) := by
  have hp : ∀ n : Nat, Measurable (fun x => decide
      ((powerBounds fmt (oracle x)).compare (oracle x) (lowerExponent fmt+n) ≠ .lt)) := by
    intro n
    exact (Measurable.of_discrete (f := fun o : Ordering => decide (o ≠ .lt))).comp
      (measurable_bounds_compare oracle hm fmt _ measurable_const)
  have hs := measurable_bisect _ hp ((exponentSpan fmt).log2+1) 0 (exponentSpan fmt)
  exact (Measurable.of_discrete (f := fun n : Nat => lowerExponent fmt+(n : Int))).comp hs

theorem measurable_truncated (fmt : FloatFormat) (exponent : α → Int) (he : Measurable exponent) :
    Measurable (fun x => truncatedMantissa fmt (oracle x) (exponent x)) := by
  have hp : ∀ n : Nat, Measurable (fun x => decide
      (oracle x ((n : ℚ)*powerOfTwo (exponent x)) ≠ .lt)) := by
    intro n
    have hq : Measurable (fun x => (n : ℚ)*powerOfTwo (exponent x)) :=
      (Measurable.of_discrete (f := fun e : Int => (n : ℚ)*powerOfTwo e)).comp he
    exact (Measurable.of_discrete (f := fun o : Ordering => decide (o ≠ .lt))).comp
      (measurable_query oracle hm _ hq)
  exact measurable_bisect _ hp (fmt.fracWidth+3) 0 (2^(fmt.fracWidth+3))

theorem measurable_roundMagnitude (fmt : FloatFormat) (mode : Model.IEEERoundingMode) (sign : Bool) :
    Measurable (fun x => roundMagnitude fmt mode sign (oracle x)) := by
  have he : Measurable (fun x => certificateExponent fmt (binade fmt (oracle x))) :=
    (Measurable.of_discrete (f := certificateExponent fmt)).comp (measurable_binade oracle hm fmt)
  have hmant := measurable_truncated oracle hm fmt _ he
  have hq : Measurable (fun x =>
      ((truncatedMantissa fmt (oracle x) (certificateExponent fmt (binade fmt (oracle x))) : ℚ)*
        powerOfTwo (certificateExponent fmt (binade fmt (oracle x))))) :=
    (Measurable.of_discrete (f := fun p : Nat × Int => (p.1 : ℚ)*powerOfTwo p.2)).comp (hmant.prodMk he)
  have hexact := measurable_query oracle hm _ hq
  have hpack : Measurable (fun p : Nat × Int × Ordering =>
      roundLocated fmt mode sign (p.1/4) (p.2.1+2) (decide (2 ≤ p.1%4))
        (p.1%2 == 1 || !(p.2.2 == .eq))) := Measurable.of_discrete
  have hresult := hpack.comp (hmant.prodMk (he.prodMk hexact))
  have hl := measurable_bounds_compare oracle hm fmt (fun _ => lowerExponent fmt) measurable_const
  have hu := measurable_bounds_compare oracle hm fmt (fun _ => upperExponent fmt) measurable_const
  have hls : MeasurableSet {x |
      (powerBounds fmt (oracle x)).compare (oracle x) (lowerExponent fmt) = .lt} := by
    simpa only [Set.preimage,Set.mem_singleton_iff] using hl (measurableSet_singleton (.lt : Ordering))
  have hus : MeasurableSet {x |
      (powerBounds fmt (oracle x)).compare (oracle x) (upperExponent fmt) ≠ .lt} := by
    simpa only [Set.preimage,Set.mem_singleton_iff,Set.compl_ofPred] using
      (hu (measurableSet_singleton (.lt : Ordering))).compl
  dsimp only [roundMagnitude]
  exact measurable_const.ite hus (measurable_const.ite hls hresult)

theorem measurable_roundSigned (fmt : FloatFormat) (mode : Model.IEEERoundingMode) (zeroSign : Bool) :
    Measurable (fun x => roundSigned fmt mode (oracle x) zeroSign) := by
  have hn : ∀ q : ℚ, Measurable (fun x => (oracle x (-q)).swap) := by
    intro q
    exact (Measurable.of_discrete (f := Ordering.swap)).comp (hm _)
  dsimp only [roundSigned]
  refine measurable_query (fun (x : α) (o : Ordering) => match o with
    | .eq => Model.zero fmt zeroSign
    | .gt => roundMagnitude fmt mode false (oracle x)
    | .lt => roundMagnitude fmt mode true (fun q => (oracle x (-q)).swap)) ?_
      (fun x => oracle x 0) (hm 0)
  · intro o
    cases o
    · exact measurable_roundMagnitude _ hn fmt mode true
    · exact measurable_const
    · exact measurable_roundMagnitude oracle hm fmt mode false

end Oracle

@[fun_prop] theorem measurable_roundReal (fmt : FloatFormat) (mode : Model.IEEERoundingMode)
    (zeroSign : Bool) : Measurable (fun x : ℝ => Model.roundReal fmt mode x zeroSign) :=
  measurable_roundSigned _ measurable_real_cmp fmt mode zeroSign

@[fun_prop] theorem measurable_ieeeRounded (mode : Model.IEEERoundingMode) :
    Measurable (IEEEUniform.ieeeRounded mode) :=
  (Measurable.of_discrete (f := fun m : Model FloatFormat.binary64 =>
    Float.ofModel (Model.toFloatModel m))).comp (measurable_roundReal FloatFormat.binary64 mode false)

end Stochastic.IEEEOracleMeasurable
