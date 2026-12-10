-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.CDFTransport.Coordinate
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section
namespace Stochastic.ProductOrderTransport
open Set MeasureTheory
open scoped BigOperators

theorem product_swap_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (first : Measure α) (second : Measure β) [IsProbabilityMeasure first] [IsProbabilityMeasure second]
    (event : Set (α × β)) (measurable : MeasurableSet event) :
    (first.prod second).real event=(second.prod first).real (Prod.swap ⁻¹' event) := by
  rw [← Measure.prod_swap]
  exact map_measureReal_apply measurable_swap measurable

def CoordinateMonotone {n : Nat} (event : Set (Fin n → ℝ)) : Prop :=
  ∀ i values, IsLowerSet {x | Function.update values i x∈event} ∨
    IsUpperSet {x | Function.update values i x∈event}

theorem tail_coordinate_monotone {n : Nat} (event : Set (Fin (n+1) → ℝ))
    (monotone : CoordinateMonotone event) (head : ℝ) :
    CoordinateMonotone ((fun values : Fin n → ℝ => Fin.cons head values) ⁻¹' event) := by
  intro i values
  have h := monotone i.succ (Fin.cons head values)
  have same : {x | Function.update (Fin.cons head values) i.succ x∈event}=
      {x | Function.update values i x∈(fun values : Fin n → ℝ => Fin.cons head values) ⁻¹' event} := by
    ext x
    change Function.update (Fin.cons head values) i.succ x∈event ↔
      Fin.cons head (Function.update values i x)∈event
    rw [Fin.cons_update]
  rw [same] at h
  exact h

/-- A coordinate-monotone event pays the sum of univariate CDF errors.
It does not pay the number of label pairs or a vector total-variation error. -/
theorem pi_event_bound (n : Nat) : ∀ (actual ideal : Fin n → Measure ℝ)
    [∀ i,IsProbabilityMeasure (actual i)] [∀ i,IsProbabilityMeasure (ideal i)]
    (error : Fin n → ℝ) (_ : ∀ i,0≤error i)
    (_ : ∀ i t,|(actual i).real (Iic t)-(ideal i).real (Iic t)|≤error i)
    (_ : ∀ i t,|(actual i).real (Iio t)-(ideal i).real (Iio t)|≤error i)
    (event : Set (Fin n → ℝ)) (_ : MeasurableSet event)
    (_ : CoordinateMonotone event),
    |(Measure.pi actual).real event-(Measure.pi ideal).real event|≤∑ i,error i := by
  induction n with
  | zero =>
      intro actual ideal _ _ error _ _ _ event _ _
      have same : actual=ideal := funext (fun i => Fin.elim0 i)
      rw [same,sub_self,abs_zero]
      simp
  | succ n ih =>
      intro actual ideal _ _ error nonnegative closed opened event measurable monotone
      let paired := (fun pair : ℝ × (Fin n → ℝ) => Fin.cons pair.1 pair.2) ⁻¹' event
      have pair_measurable : MeasurableSet paired := (show Measurable (fun pair : ℝ × (Fin n → ℝ) => Fin.cons pair.1 pair.2) by fun_prop) measurable
      have swapped_measurable : MeasurableSet (Prod.swap ⁻¹' paired) := measurable_swap pair_measurable
      have head_error :
          |((actual 0).prod (Measure.pi (fun i : Fin n => actual i.succ))).real paired-
            ((ideal 0).prod (Measure.pi (fun i : Fin n => actual i.succ))).real paired|≤error 0 := by
        rw [product_swap_real _ _ paired pair_measurable,product_swap_real _ _ paired pair_measurable]
        apply single_coordinate _ (actual 0) (ideal 0) (error 0) (nonnegative 0) (closed 0) (opened 0)
          (Prod.swap ⁻¹' paired) swapped_measurable
        intro others
        have h := monotone 0 (Fin.cons (0 : ℝ) others)
        change IsLowerSet {x | Fin.cons x others∈event} ∨
          IsUpperSet {x | Fin.cons x others∈event}
        simpa only [Fin.update_cons_zero] using h
      have tail_error :
          |((ideal 0).prod (Measure.pi (fun i : Fin n => actual i.succ))).real paired-
            ((ideal 0).prod (Measure.pi (fun i : Fin n => ideal i.succ))).real paired|≤
              ∑ i : Fin n,error i.succ := by
        rw [real_product _ _ paired pair_measurable,real_product _ _ paired pair_measurable]
        apply integral_difference (ideal 0) _ _
          (Measure.integrable_measure_prodMk_left pair_measurable (measure_ne_top _ _))
          (Measure.integrable_measure_prodMk_left pair_measurable (measure_ne_top _ _))
          (∑ i : Fin n,error i.succ)
        intro head
        exact ih (fun i => actual i.succ) (fun i => ideal i.succ) (fun i => error i.succ)
          (fun i => nonnegative i.succ) (fun i => closed i.succ) (fun i => opened i.succ)
          ((fun values : Fin n → ℝ => Fin.cons head values) ⁻¹' event)
          ((show Measurable (fun values : Fin n → ℝ => Fin.cons head values) by fun_prop) measurable)
          (tail_coordinate_monotone event monotone head)
      rw [pi_cons_real actual event measurable,pi_cons_real ideal event measurable,Fin.sum_univ_succ]
      exact (abs_sub_le _ _ _).trans (add_le_add head_error tail_error)

end Stochastic.ProductOrderTransport
